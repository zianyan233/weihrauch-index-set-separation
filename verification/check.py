#!/usr/bin/env python3
"""Exact finite regression tests, not a proof of a computability theorem.

We vary abstract finite domains, delays, and phase histories. No search for
a fixed point in a finite universal machine is attempted: there is no such
machine here. The separate Lean proof uses actual partial-recursive programs.
"""
from itertools import product


def row_cases():
    cases, retract, both = 0, 0, set()
    # All 6-bit domains, optionally followed by an infinite progression.
    for mask, stride, e, d in product(range(64), (0, 2, 5), range(8), (None, 1, 3, 9)):
        def target(x):
            if x < 6:
                return x % 3 if mask >> x & 1 else None
            return x % 3 if stride and (x - 6) % stride == 0 else None

        def seen(t, x):
            return target(x) if x + 1 + (mask + x) % 4 <= t else None

        def halt(t):
            return d is not None and t >= e + d

        def approx(t):
            return any(seen(t, x) is not None and (not halt(t) or halt(x))
                       for x in range(e, t))

        # For a finite domain its entire support is known; an infinite
        # arithmetic progression always advances beyond the halt time.
        mode = bool(stride) or any(target(x) is not None and
                                   (d is None or halt(x)) for x in range(e, 6))
        bits = [approx(t) for t in range(32)]
        assert all(b == mode for b in bits[25:])
        retract += int(any(a and not b for a, b in zip(bits, bits[1:])))

        def switched(x):
            return target(x) if not halt(x) else (None if mode else 0)

        equal_on_test_range = all(switched(x) == target(x) for x in range(32))
        assert equal_on_test_range == (d is None)
        if d is not None:
            both.add(mode)
        cases += 1
    assert both == {False, True} and retract > 0
    print(f"PASS: {cases} domain/halting cases, including {retract} retractions.")


def restart_cases():
    # Five data points per partial function. The guess at each stage
    # either diverges, selects a target, or chooses one depending on P.
    graphs = (
        frozenset(),
        frozenset((x, 0) for x in range(5)),
        frozenset((x, 1) for x in range(5)),
        frozenset({(0, 0), (2, 1), (4, 0)}),
        frozenset({(0, 1), (1, 1), (3, 0)}),
    )
    views = [[frozenset((x, y) for x, y in graph if x + 1 + (x + j) % 3 <= t)
              for t in range(14)] for j, graph in enumerate(graphs)]

    def response(base, h):
        if h == 0:
            return None, 0
        j = h - 1 if h < 5 else (len(base) + 4) % 5
        return j, 1 + (h + 2 * len(base)) % 6

    count = blocked = copied = failed = 0
    for guesses in product(range(6), repeat=6):
        # The sixth label is the permanent one. Test earlier collisions
        # and divergence with no promise on the provisional labels.
        base = previous = union = frozenset()
        prior = None
        for t, h in enumerate(guesses + (guesses[-1],) * 8):
            if h != prior:
                base = previous
            if t == 5:
                final_base = base
            if t > 5:
                assert final_base == base
            j, ready = response(base, h)
            snapshot = base
            if j is not None and ready <= t and base <= views[j][t]:
                snapshot = views[j][t]
            assert base <= snapshot and previous <= snapshot
            union = union | snapshot
            assert union == snapshot
            prior, previous = h, snapshot
        # Past t=7 all bounded target graphs and responses have settled.
        j, ready = response(final_base, guesses[-1])
        if j is None:
            assert union == final_base
            failed += 1
        elif final_base <= graphs[j]:
            assert union == graphs[j]
            copied += 1
        else:
            assert union == final_base and union != graphs[j]
            blocked += 1
        count += 1
    assert min(blocked, copied, failed) > 0
    print(f"PASS: {count} histories: {copied} copies, {blocked} incompatible, {failed} undefined.")


def prefix_cases():
    # A reader may succeed at only one length along the true name. It
    # may also return arbitrary wrong values on inconsistent prefixes.
    n = 0
    for word in product((0, 1), repeat=7):
        for j in range(8):
            for value in (0, 3, 19):
                def read(prefix):
                    if prefix != word[:len(prefix)]:
                        return value + 1
                    return value if len(prefix) == j else None

                for t in range(j + 1, 9):
                    # Perturb all entries with index >= t-1. Thus all
                    # coordinates < j are reliable for these stages.
                    guessed = word[:t-1] + tuple(1 - b for b in word[t-1:])
                    answers = [read(guessed[:k]) for k in range(t)]
                    assert next(a for a in answers if a is not None) == value
                    n += 1
    print(f"PASS: {n} finite-prefix recovery checks; length zero included.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O; these checks use assertions.")
    row_cases()
    restart_cases()
    prefix_cases()

