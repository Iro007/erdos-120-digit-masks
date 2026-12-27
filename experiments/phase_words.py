"""Exact check for thin masks in the similarity problem, using only stdlib."""

from fractions import Fraction
from itertools import product


def representative(x, accepted, i, base):
    """Any accepted completion of the required row prefix, if available."""
    target = x[:i] + ((x[i] + 1) % base,)
    return next((word for word in accepted if word[:i + 1] == target), None)


def witness(word, rows, base):
    """Construct a single dilation with independently prescribed suffixes."""
    scales = [base ** (2 << i) for i in range(len(word))]

    def encode(y):
        return tuple(int(y * scale) % base for scale in scales)

    x = sum(Fraction(d, scale) for d, scale in zip(word, scales))
    t = Fraction(1)
    for i, row in enumerate(rows):
        for k in range(i + 1, len(word)):
            t += ((row[k] - word[k]) % base) * Fraction(scales[i], scales[k])
    assert encode(x) == word and 1 <= t < 2
    for scale, row in zip(scales, rows):
        assert 0 <= x + t / scale <= 1
        assert encode(x + t / scale) == row
    if scales:
        assert encode(x + t / scales[-1] ** 2) == word
    return x, t


def check(m, base):
    words = list(product(range(base), repeat=m))
    largest_stalled = 0
    centers = 0
    for mask in range(1 << len(words)):
        accepted = [w for k, w in enumerate(words) if (mask >> k) & 1]
        possible = 0
        for x in accepted:
            rows = [representative(x, accepted, i, base) for i in range(m)]
            if None in rows:
                continue
            witness(x, rows, base)
            possible += 1
        assert possible >= 2 * len(accepted) - len(words)
        centers += possible
        if not possible:
            largest_stalled = max(largest_stalled, len(accepted))
    print(f"base={base} m={m} masks={1 << len(words)} "
          f"centers_with_witness={centers} largest_stalled={largest_stalled}/{len(words)}")


if __name__ == "__main__":
    for params in [(0, 2), (1, 2), (2, 2), (3, 2), (2, 3), (2, 4), (4, 2)]:
        check(*params)
