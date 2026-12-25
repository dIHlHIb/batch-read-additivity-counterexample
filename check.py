"""Verify the finite certificate and arithmetic. Python 3.10+, standard library."""
import re
from itertools import combinations
from math import comb
from pathlib import Path
from functools import reduce
from operator import xor


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def power(word, j):
    """Move each set bit by j steps in its own cycle of length 6 or 9."""
    return sum(1 << ((i+j) % 6 if i < 6 else 6 + (i-6+j) % 9)
               for i in range(15) if (word >> i) & 1)


def unpack(rows):
    for line, row in enumerate(rows, 1):
        r, a, b, c = row
        require(1 <= r <= 18 and all(0 < w < 32768 for w in (a, b, c)),
                f"invalid row {line}")
        for j in range(r):
            yield tuple(power(w, j) for w in (a, b, c))


def six_sets(rows):
    words = {i for i in range(32768) if i.bit_count() == 6}
    v = 63
    require(len(words) == 5005 and reduce(xor, words) == 0, "six-set sum")
    pairs = [(x, x ^ v) for x in words if x < (x ^ v) and (x ^ v) in words]
    triples = list(unpack(rows))
    groups = [(v,)] + pairs + triples
    used = [x for group in groups for x in group]
    require(len(used) == len(set(used)), "overlapping recovery sets")
    require(words.issuperset(used), "invalid column")
    require(all(reduce(xor, g) == v for g in groups), "incorrect XOR")
    unused = tuple(words.difference(used))
    require((len(pairs), len(triples), len(unused)) == (840, 1088, 60),
            "wrong counts")
    require(reduce(xor, unused) == v, "incorrect complement XOR")
    groups.append(unused)
    return words, groups


def lookup(images):
    """For a block of input bits, tabulate the action on all masks."""
    table = [0]
    for im in images:
        table += [x | im for x in table]
    return table


def puncture(words, groups):
    # Puncture v. Drop bit 14 from each remaining even word.
    v = 63
    mask = (1 << 14) - 1
    code = {x & mask for x in words - {v}}
    require(len(code) == 5004, "projection collision")
    span = {0}
    for x in code:
        if x not in span:
            span.update([y ^ x for y in span])
    require(len(span) == 1 << 14, "rank below 14")

    # Replay the disjoint recoveries for every stored target, explicitly
    # in 14 dimensions. Swap unmatched bits to send v to the target.
    for t in words - {v}:
        images = [1 << i for i in range(15)]
        inside = [i for i in range(6) if not ((t >> i) & 1)]
        outside = [i for i in range(6, 15) if (t >> i) & 1]
        for i, j in zip(inside, outside, strict=True):
            images[i], images[j] = images[j], images[i]
        lo, hi = lookup(images[:8]), lookup(images[8:])
        seen = set()
        count = size = 0
        for g in groups:
            row = [(lo[x & 255] | hi[x >> 8]) & mask for x in g]
            if v in row:
                continue
            require(reduce(xor, row) == (t & mask), "wrong projected XOR")
            seen.update(row)
            size += len(row)
            count += 1
        require(count == 1929 and len(seen) == size and seen <= code,
                f"invalid packing for {t}")
    return len(code), count


def simplex():
    # A basis change carries any nonzero target to 1.
    words = set(range(1, 1 << 14))
    pairs = [(x, x ^ 1) for x in words if x < (x ^ 1)]
    require(len(pairs) == 8191 and {x for g in pairs for x in g} == words - {1},
            "simplex partition")
    return len(words), 1 + len(pairs)


def bounds(layers, u, size, demand, length, b):
    n = layers * size + u
    t = layers * demand + b
    require(2*t > n and 0 < u < size, "support condition")
    need = size * (3*t - n) - 2*n
    # For balanced counts, count one pair at every shared height.
    supply = sum(comb(size if h <= layers else u, 2)
                 for h in range(1, layers+2))
    deficit = need - supply
    require(deficit == size * (3*b - u) - u*(u+3)//2 > 0, "pair bound")
    separate = layers * size + length
    print(f"lambda = {layers}, t = {t:,}, separate <= {separate:,}, "
          f"joint >= {n+1:,}, gap >= {n+1-separate}")
    print(f"  pairs required {need:,}, possible at most {supply:,}, "
          f"deficit {deficit:,}")
    return separate, n+1, deficit


def tests(rows):
    # Negative controls preserve the nominal number of developed triples.
    r, a, b, c = rows[0]
    for bad in ((r, a, b, a), (r, a, b, c ^ 1), (r, a, b, c ^ 65)):
        try:
            six_sets([bad] + rows[1:])
        except ValueError:
            continue
        raise ValueError("accepted a corrupted certificate")
    # Check the pair maximum on every multiplicity vector for 3 and 7
    # types through total 8. Use weak compositions, including zero counts.
    for L in (3, 7):
        for n in range(9):
            lam, u = divmod(n, L)
            cap = lam * comb(L, 2) + comb(u, 2)
            largest = 0
            for bars in combinations(range(n+L-1), L-1):
                m = [j-i-1 for i, j in zip((-1,)+bars, bars+(n+L-1,))]
                largest = max(largest, sum(min(x, y) for x, y in combinations(m, 2)))
            require(largest == cap, "balancing identity")


def main():
    root = Path(__file__).resolve().parent
    lines = (root / "triples.txt").read_text(encoding="ascii").splitlines()
    rows = [tuple(map(int, line.split())) for line in lines]
    require(len(rows) == 89, "row count")
    # Compare with the paper's three printed blocks, ordered down each block.
    source = (root / "paper.tex").read_text(encoding="utf-8")
    table = re.findall(r"\\entry\{(\d+)\}\{(\d+)\}\{(\d+)\}", source)
    printed = [tuple(map(int, e)) for col in range(3) for e in table[col::3]]
    require(printed == [r[:3] for r in rows], "table and data disagree")
    tests(rows)
    words, groups = six_sets(rows)
    print("5005 columns, 1 singleton + 840 pairs + 1088 triples + 1 complement")
    length, b = puncture(words, groups)
    print(f"Rank 14 after deletion, verified {b} recoveries for all {length} targets")
    size, demand = simplex()
    require((size, demand) == (16383, 8192), "simplex parameters")
    require((1148*size, 1148*demand) == (18807684, 9404416), "first term")
    print(f"First term at demand {1148*demand:,} = {1148*size:,}")
    for layers, u, expected in [(1148, 5005, (18812688, 18812690, 278986)),
                                (1161, 5018, (19025667, 19025682, 838))]:
        result = bounds(layers, u, size, demand, length, b)
        require(result == expected, "numerical example")
    print("PASS")


if __name__ == "__main__":
    main()
