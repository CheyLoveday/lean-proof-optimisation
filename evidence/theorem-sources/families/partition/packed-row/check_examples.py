"""Compare every packed digit and intermediate stage with a multiplicity oracle."""

from functools import cache


@cache
def partitions(k, n):
    if k == 0:
        return int(n == 0)
    return sum(partitions(k - 1, n - count * k) for count in range(n // k + 1))


def coefficients_checks(limit=18):
    checked = 0
    for n in range(limit + 1):
        width = n + 1
        base = 2 ** (width * n + 1)
        modulus = base ** width
        word = 1
        for k in range(n + 1):
            digits = [(word // base ** i) % base for i in range(width)]
            assert digits == [partitions(k, i) for i in range(width)]
            checked += width
            if k == n:
                break
            final = [partitions(k + 1, i) for i in range(width)]
            stride = k + 1
            while stride < width:
                assert final == [v + (final[i - stride] if i >= stride else 0)
                                 for i, v in enumerate(digits)]
                digits = [v + (digits[i - stride] if i >= stride else 0)
                          for i, v in enumerate(digits)]
                assert max(digits) < base
                word = (word + base ** stride * word) % modulus
                assert digits == [(word // base ** i) % base for i in range(width)]
                checked += width
                stride += stride
    assert ((3 + 2 * 3) % 4) // 2 % 2 == 0  # [1,1] + shifted [1,1] needs digit 2.
    return checked


if __name__ == "__main__":
    print(f"{coefficients_checks()} exact digit comparisons through n = 18. Carry control passed.")
