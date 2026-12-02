"""Compute the first return of a nonempty word under a fixed cyclic shift."""

from itertools import product
from math import gcd


def rotations_until_return(word: str, shift: int) -> int:
    """Least positive number of shifts restoring the whole indexed word."""
    if not word:
        raise ValueError("The cyclic word must have positive length.")
    spatial_period = (word + word).index(word, 1)
    return spatial_period // gcd(spatial_period, shift)


def first_return_by_stepping(word: str, shift: int) -> int:
    """Direct rotation used for the finite comparison."""
    cut = -shift % len(word)
    row = word
    for ticks in range(1, len(word) + 1):
        row = row[cut:] + row[:cut]
        if row == word:
            return ticks
    raise AssertionError("A full cycle of shifts must restore the word.")


def check_small_words() -> int:
    comparisons = 0
    for width in range(1, 9):
        for cells in product("01", repeat=width):
            word = "".join(cells)
            for shift in range(-width, width + 1):
                observed = first_return_by_stepping(word, shift)
                if rotations_until_return(word, shift) != observed:
                    raise AssertionError((word, shift, observed))
                comparisons += 1
    return comparisons


if __name__ == "__main__":
    for example in ("100000000000", "100010001000"):
        print(f"{example} shifted by 2 returns in {rotations_until_return(example, 2)} ticks")
    print(f"{check_small_words()} finite word and shift comparisons passed")
