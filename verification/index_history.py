"""Index named Lean proposition headers in a frozen Git history without Lean."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import tempfile


HEADER = re.compile(
    r"^[ \t]*(?:@\[[^\n]*?\][ \t]*)*"
    r"(?:(?:private|protected|local|scoped|noncomputable|unsafe|partial)\s+)*"
    r"(theorem|lemma|axiom)[ \t]+(«[^»\n]+»|[^\s(:{\[;]+)",
    re.MULTILINE,
)
BLOCK = re.compile(r'/\-|-/')
SYNTAX = re.compile(r'/\-|-/|--[^\n]*|"(?:\\.|[^"\\])*"')


def mask_comments(text: str) -> str:
    output = []
    end = 0
    depth = 0
    while match := (BLOCK if depth else SYNTAX).search(text, end):
        span = text[end:match.start()]
        output.append(re.sub(r"[^\n]", " ", span) if depth else span)
        value = match.group()
        if value == "/-":
            depth += 1
        elif value == "-/" and depth:
            depth -= 1
        output.append(re.sub(r"[^\n]", " ", value))
        end = match.end()
    tail = text[end:]
    output.append(re.sub(r"[^\n]", " ", tail) if depth else tail)
    return "".join(output)


def index(repository: Path, pin: str, output_path: Path) -> None:
    git = ["git", f"--git-dir={repository}"]
    commits = subprocess.check_output([*git, "rev-list", "--all"], text=True).splitlines()
    objects = {}
    unique_paths = set()
    for commit in dict.fromkeys([pin, *commits]):
        tree = subprocess.check_output([*git, "ls-tree", "-r", "-z", commit])
        for entry in tree.split(b"\0"):
            if not entry.endswith(b".lean"):
                continue
            meta, path = entry.split(b"\t", 1)
            _, kind, object_id = meta.decode("ascii").split()
            if kind == "blob":
                name = path.decode("utf-8")
                unique_paths.add(name)
                objects.setdefault(object_id, (commit, name))

    header_count = 0
    paths_with_headers = 0
    with tempfile.TemporaryFile() as request:
        request.write(("\n".join(sorted(objects)) + "\n").encode("ascii"))
        request.seek(0)
        with subprocess.Popen([*git, "cat-file", "--batch"], stdin=request,
                              stdout=subprocess.PIPE) as reader, output_path.open("w") as output:
            assert reader.stdout is not None
            for object_id in sorted(objects):
                resolved, kind, size = reader.stdout.readline().decode("ascii").split()
                if resolved != object_id or kind != "blob":
                    raise ValueError(f"Unexpected Git object: {resolved} {kind}")
                data = reader.stdout.read(int(size))
                if reader.stdout.read(1) != b"\n" or len(data) != int(size):
                    raise ValueError(f"Invalid Git framing: {object_id}")
                source = mask_comments(data.decode("utf-8", errors="replace"))
                declarations = [[source.count("\n", 0, match.start()) + 1, *match.groups()]
                                for match in HEADER.finditer(source)]
                if declarations:
                    paths_with_headers += 1
                    header_count += len(declarations)
                    commit, path = objects[object_id]
                    row = {"git_blob": object_id, "source_commit": commit, "source_path": path,
                           "source_sha256": sha256(data).hexdigest(), "lexical_headers": declarations}
                    output.write(json.dumps(row, separators=(",", ":"), ensure_ascii=False) + "\n")
            if reader.wait():
                raise ValueError("Git object batch failed")
    print(json.dumps({"commits": len(commits), "distinct_lean_paths": len(unique_paths),
                      "distinct_lean_blobs": len(objects), "blobs_with_matched_headers": paths_with_headers,
                      "matched_headers": header_count}, sort_keys=True))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("repository", type=Path)
    cli.add_argument("pin")
    cli.add_argument("output", type=Path)
    args = cli.parse_args()
    index(args.repository, args.pin, args.output)
