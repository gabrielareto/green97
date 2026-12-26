"""Retrospective check of three sampling laws, using one-based coordinates.

Written with ChatGPT for G2.0. This does not run the historical R scripts.
It illustrates the difference between populations, not an asymptotic test.
Run with Python 3, with assertions enabled.
"""
from collections import Counter
from itertools import combinations, permutations, product


def compatible(a, b):
    i, j = a
    r, c = b
    return i != r and j != c and i + j != r + c and i - j != r - c


def profile(a, b):
    free = [x for x in cells if compatible(x, a) and compatible(x, b)]
    frames = Counter(min(i, j, 9 - i, 9 - j) for i, j in free)
    return tuple(frames[h] for h in range(1, 5))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for this check.")
    axis = range(1, 9)
    cells = list(product(axis, repeat=2))
    hits = {(a, b): sum(profile(a, b)) for a, b in product(cells, repeat=2)}
    legal = {key: k for key, k in hits.items() if compatible(*key)}
    pairs = {(a, b) for a, b in legal if a < b}
    assert (len(hits), sum(hits.values())) == (4096, 103904)
    assert (len(legal), sum(legal.values()), len(pairs)) == (2576, 61920, 1288)
    triples = sum(all(compatible(*p) for p in combinations(t, 2))
                  for t in combinations(cells, 3))
    assert 6 * triples == sum(legal.values())
    completions = Counter()
    solutions = 0
    for perm in permutations(axis):
        # Distinct rows and columns are automatic. Check each diagonal family.
        if len({i + j for i, j in zip(axis, perm)}) != 8:
            continue
        if len({i - j for i, j in zip(axis, perm)}) != 8:
            continue
        solutions += 1
        completions.update(combinations(zip(axis, perm), 2))
    blocked = sum(completions[t] == 0 for t in pairs)
    assert (solutions, blocked, sum(completions.values())) == (92, 236, 92 * 28)
    assert set(completions) <= pairs
    print("All ordered draws and available-square incidences", len(hits), sum(hits.values()))
    print("Legal ordered draws and available-square incidences", len(legal), sum(legal.values()))
    print("Legal unordered pairs and triples", len(pairs), triples)
    print("Full solutions and legal pairs in none of them", solutions, blocked)
    for t, expected in [(((1, 1), (2, 3)), 0), (((1, 1), (2, 5)), 1)]:
        assert t in pairs and profile(*t) == (9, 10, 5, 1) and completions[t] == expected
        print("Pair", t, "free by frame", profile(*t), "completions", completions[t])
