"""Check direct WP, registration and open calls on a finite source language.

A query consists of an entry, a mutable cell holding a function ID and a
two-bit set of acceptable Boolean returns. No heap separation or concurrency.
"""

from collections import deque
from itertools import combinations, product

BODIES = (
    "zero", "one", "fault", "call0", "call1", "callCell", "write0", "write1",
    "either", "flipCall", "orFault", "cellValue",
)
KEYS = tuple(product(range(2), range(2), range(4)))
ALL = frozenset(KEYS)
VISIBLE = frozenset(k for k in KEYS if k[0] == 0)


def body_ok(code, table, cell, post):
    if code == "zero":
        return bool(post & 1)
    if code == "one":
        return bool(post & 2)
    if code in ("fault", "orFault"):
        return False
    if code == "cellValue":
        return bool(post & (1 << cell))
    if code == "either":
        return (0, cell, post) in table and (1, cell, post) in table
    if code == "flipCall":
        flipped = ((post & 1) << 1) | ((post & 2) >> 1)
        return (cell, cell, flipped) in table
    if code == "callCell":
        return (cell, cell, post) in table
    if code in ("call0", "call1"):
        return (int(code[-1]), cell, post) in table
    assert code in ("write0", "write1")
    f = int(code[-1])
    return (f, f, post) in table


def step(program, table):
    return frozenset(
        (f, c, q) for f, c, q in KEYS if body_ok(program[f], table, c, q)
    )


def fixed_point(transform, start):
    table = start
    while True:
        updated = transform(table)
        if updated == table:
            return table
        table = updated


def oracle(program, entry, cell, post):
    """Independent search for a bad finite execution.

    All suspended return continuations compose to identity or Boolean
    negation. One parity bit suffices even for unbounded stacks.
    """
    queue = deque([(entry, cell, 0)])
    seen = set()
    while queue:
        key = queue.popleft()
        if key in seen:
            continue
        seen.add(key)
        f, c, neg = key
        op = program[f]
        if op in ("fault", "orFault"):
            # A single fault path refutes safety, even with a returning branch.
            return False
        if op in ("zero", "one", "cellValue"):
            value = {"zero": 0, "one": 1, "cellValue": c}[op]
            if not post & (1 << (value ^ neg)):
                return False
            continue
        queue.extend({
            "either": [(0, c, neg), (1, c, neg)],
            "flipCall": [(c, c, 1 - neg)],
            "callCell": [(c, c, neg)],
            "call0": [(0, c, neg)],
            "call1": [(1, c, neg)],
            "write0": [(0, 0, neg)],
            "write1": [(1, 1, neg)],
        }[op])
    return True


def lookup(table, f, c, q):
    """A registered postcondition may be strengthened on the provider side."""
    return any((f, c, p) in table and p & q == p for p in range(4))


def closed_experiment():
    safe = total = valid = missing = registered = indirect = 0
    models = {}
    for program in product(BODIES, repeat=2):
        def advance(t):
            return step(program, t)

        nu = fixed_point(advance, ALL)
        mu = fixed_point(advance, frozenset())
        models[program] = nu
        assert mu <= nu and nu == advance(nu)
        assert nu == frozenset(k for k in KEYS if oracle(program, *k))
        safe += len(nu)
        total += len(mu)
        # The complete table is deliberately given the semantic answer.
        assert nu == frozenset(k for k in KEYS if lookup(nu, *k))
        # Omit all interface rows at entry 1, then prune dependencies.
        table = fixed_point(lambda t: t & advance(t), nu & VISIBLE)
        assert table <= advance(table)
        certified = frozenset(k for k in KEYS if lookup(table, *k))
        assert certified <= nu
        registered += len(certified)
        missing += len(nu - certified)
        indirect += len((nu - certified) & VISIBLE)
        for size in (1, 2):
            for rows in combinations(KEYS, size):
                certificate = frozenset(rows)
                if certificate <= advance(certificate):
                    valid += 1
                    assert certificate <= nu

    assert (safe, total, valid, registered, missing, indirect) == (
        1408, 360, 3512, 432, 976, 272
    )
    print("programs", len(models), "queries", len(models) * len(KEYS))
    print("safe", safe, "inductive", total, "small certificates accepted", valid)
    print("without code 1", registered, "missing", missing, "at visible entry", indirect)
    assert (0, 0, 0) in models["call0", "one"]
    assert (0, 0, 0) not in fixed_point(lambda t: step(("call0", "one"), t), frozenset())
    assert (0, 0, 1) not in models["one", "zero"]
    assert (0, 1, 1) in models["write0", "one"]
    forged = {(0, 0, 1)}
    assert lookup(forged, 0, 0, 1) and not forged <= step(("one", "one"), forged)
    return models


def open_experiment(models):
    """Hide the callback body but give both clients the same contract.

    At entry 1 the client can only exploit the stated postcondition. Compare
    with all concrete implementations that meet it for both initial cells.
    """
    results = []
    for promised in range(4):
        assumption = {(1, c, promised) for c in range(2)}
        boundary = frozenset(k for k in KEYS if lookup(assumption, *k))
        worlds = hits = 0
        for client in BODIES:
            compatible = [
                models[client, b] for b in BODIES if assumption <= models[client, b]
            ]
            assert compatible
            worlds += len(compatible)
            robust = VISIBLE.intersection(*compatible)

            def check_client(t):
                return frozenset(
                    k for k in VISIBLE if body_ok(client, t | boundary, k[1], k[2])
                )

            justified = fixed_point(check_client, VISIBLE)
            assert justified == robust
            hits += len(justified)
        results.append((hits, worlds))
    assert results == [(68, 59), (52, 78), (52, 77), (44, 110)]
    print("open queries", len(BODIES) * len(VISIBLE) * 4,
          "robust", sum(hits for hits, _ in results), "disagreements", 0)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this experiment with Python assertions enabled.")
    open_experiment(closed_experiment())
    print("all checks passed")
