"""Finite witnesses for the distinctions in docs/Roadmap.md.

Graphs are complete finite transition systems. An edge label denotes an
action, so scheduling and propagation can have separate fairness conditions.
The message-passing example below is a separate two-location operational model.
"""

from itertools import combinations, product


def reachable(graph, start, avoid):
    todo = [start]
    seen = set()
    while todo:
        state = todo.pop()
        if state in seen or state in avoid:
            continue
        seen.add(state)
        todo.extend(dst for _, dst in graph[state])
    return seen


def must_reach(graph, start, goal, fair):
    """Check for a finite maximal failure or a fair infinite goal-free path.

    A maximal SCC in the reachable goal-free subgraph admits a weakly fair
    cycle walk iff it is cyclic and each action enabled everywhere in the SCC
    has an internal edge. A closed walk can visit every state and required
    edge. Every fair infinite path has a recurrent part inside such an SCC.
    Enabledness and finiteness of a run are measured in the original graph.
    """
    pending = reachable(graph, start, goal)
    if any(not graph[s] for s in pending):
        return False
    future = {s: reachable(graph, s, goal) for s in pending}
    remaining = pending.copy()
    while remaining:
        seed = next(iter(remaining))
        scc = {t for t in future[seed] if seed in future[t]}
        remaining -= scc
        internal = {a for s in scc for a, dst in graph[s] if dst in scc}
        continuous = set(fair)
        for s in scc:
            continuous.intersection_update(a for a, _ in graph[s])
        if internal and continuous <= internal:
            return False
    return True


def progress():
    # A reader can poll before a writer runs and while the write is invisible.
    graph = {
        "start": [("reader", "start"), ("writer", "hidden")],
        "hidden": [("reader", "hidden"), ("propagate", "visible")],
        "visible": [("reader", "done")],
        "done": [],
    }
    threads = {"reader", "writer"}
    answers = [must_reach(graph, "start", {"done"}, fair)
               for fair in (set(), threads, threads | {"propagate"})]
    assert answers == [False, False, True]
    # Check that the successful profile admits an actual maximal run.
    assert "done" in reachable(graph, "start", set())
    print("polling under no fairness / thread fairness / both", answers)

    # Main can finish while a detached worker keeps taking steps.
    daemon = {
        "start": [("main", "returned"), ("child", "start")],
        "returned": [("child", "returned")],
    }
    both = {"main", "child"}
    main = must_reach(daemon, "start", {"returned"}, both)
    pool = must_reach(daemon, "start", set(), both)
    assert main and not pool
    print("fair main return / fair pool termination", main, pool)

    # A fair, nonterminating server can answer every request.
    server = {
        "idle": [("client", "request")],
        "request": [("server", "reply"), ("client", "request")],
        "reply": [("client", "idle")],
    }
    assert must_reach(server, "request", {"reply"}, {"server"})
    assert not must_reach(server, "request", {"reply"}, set())
    assert not must_reach(server, "idle", set(), {"server"})

    # Weak fairness allows a worker to be enabled only intermittently.
    blink = {"on": [("switch", "off"), ("worker", "done")],
             "off": [("switch", "on")], "done": []}
    assert not must_reach(blink, "on", {"done"}, {"worker"})
    # A continuously enabled but nondeterministic action can choose a bad edge.
    choice = {"pending": [("worker", "pending"), ("worker", "done")], "done": []}
    assert not must_reach(choice, "pending", {"done"}, {"worker"})
    assert not must_reach({"blocked": []}, "blocked", {"done"}, {"worker"})
    assert must_reach({"only": [("go", "done")], "done": []}, "only", {"done"}, set())


def messages(release, acquire, latest=False):
    """Enumerate all six interleavings and all allowed reads.

    Each location is initially zero and written once. A write's value equals
    its timestamp. A release flag carries the writer's data timestamp. An
    acquire that reads that flag imports the carried lower bound.
    """
    outcomes = set()
    for writes in combinations(range(4), 2):
        reads = sorted(set(range(4)) - set(writes))
        flag_max = int(writes[1] < reads[0])
        data_max = int(writes[0] < reads[1])
        for flag in range(flag_max if latest else 0, flag_max + 1):
            payload = int(release and flag == 1)
            lower = data_max if latest else (payload if acquire else 0)
            outcomes.update((flag, data) for data in range(lower, data_max + 1))
    return outcomes


def message_passing():
    all_pairs = set(product(range(2), repeat=2))
    ordered = all_pairs - {(1, 0)}
    assert messages(False, False, latest=True) == ordered
    for rel, acq in product(range(2), repeat=2):
        assert messages(rel, acq) == (ordered if rel and acq else all_pairs)
    print("allowed (flag, data) relaxed", sorted(messages(False, False)))
    print("allowed (flag, data) release/acquire", sorted(messages(True, True)))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this experiment with Python assertions enabled.")
    progress()
    message_passing()
    print("all progress and visibility checks passed")
