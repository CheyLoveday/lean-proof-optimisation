#!/usr/bin/env sh
set -eu
paper_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
repo_dir=$(CDPATH= cd -- "$paper_dir/../.." && pwd)
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT HUP INT TERM
export SOURCE_DATE_EPOCH=1798329600
export MPLCONFIGDIR="$build_dir/matplotlib"
export PYTHONDONTWRITEBYTECODE=1
cp "$paper_dir/manuscript.tex" "$build_dir"
for name in rule110-cone-extinction rule110-predecessor; do
    rsvg-convert --format=pdf1.5 --output="$build_dir/$name.pdf" "$repo_dir/figures/rendered/$name.svg"
done
python3 "$paper_dir/plot-phase.py" "$build_dir/travelling-phase.pdf"
python3 "$paper_dir/plot-benchmark.py" "$build_dir/matched-instructions.pdf"
(cd "$build_dir" && tectonic --untrusted --keep-logs manuscript.tex)
cp "$build_dir/manuscript.pdf" "${1:-$paper_dir/manuscript.pdf}"
