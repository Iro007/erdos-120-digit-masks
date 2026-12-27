"""Independent check of the normalized maximum, m=2 and N_i=2**i.

Use scaled units of b**(-4). The center lies in a cell r+[0,1).
Rows 0, 1, 2 add b**2*t, t, t/b**4 to this cell, respectively.
All later rows have cell r or the cell of row 2. Adding b**3 to r
leaves both observed digits invariant. Reducing to 0 <= r < b**3
keeps the entire copy inside [0,1] because 1/b + 2/b**2 <= 1.
"""

from fractions import Fraction
from itertools import product


def feasible(increments, speeds):
    """Eliminate f from d <= f + v*t < d+1 and test t in [1,2)."""
    lower, upper = Fraction(1), Fraction(2)
    # Include the interval 0 <= f < 1 as the row with speed zero.
    rows = [(0, 0), *zip(increments, speeds)]
    for (d, v), (e, w) in product(rows, repeat=2):
        # d - v*t < e + 1 - w*t. All resulting upper bounds are strict.
        if v == w:
            if d > e:
                return False
        elif v > w:
            lower = max(lower, Fraction(d - e - 1, v - w))
        else:
            upper = min(upper, Fraction(d - e - 1, v - w))
    return lower < upper


def forbidden(base):
    speeds = (base**2, 1, Fraction(1, base**4))
    choices = (range(base**2, 2 * base**2 + 1), (1, 2), (0, 1))
    requirements = set()
    for increments in product(*choices):
        if not feasible(increments, speeds):
            continue
        for cell in range(base**3):
            mask = 0
            for d in (0, *increments):
                u = cell + d
                word = (u // base**2 % base) * base + u % base
                mask |= 1 << word
            requirements.add(mask)
    return requirements


def maximum(base):
    """Search all potentially improving lists, pruning with forbidden sets."""
    size = base**2
    conflicts = [[] for _ in range(size)]
    for mask in forbidden(base):
        last = mask.bit_length() - 1
        conflicts[last].append(mask ^ (1 << last))
    best = 0

    def visit(index, mask):
        nonlocal best
        if mask.bit_count() + size - index <= best:
            return
        if index == size:
            best = mask.bit_count()
            return
        if all(mask & c != c for c in conflicts[index]):
            visit(index + 1, mask | (1 << index))
        visit(index + 1, mask)

    visit(0, 0)
    return best


if __name__ == "__main__":
    for b in range(2, 6):
        result = maximum(b)
        print(f"b={b} m=2 max={result}/{b**2}")
        assert 3 * result + (b % 3) ** 2 == b**2
