import Std

/-! Finite witnesses for the distinctions in the roadmap. Each edge is labelled
by an action. Thread scheduling and propagation can have separate fairness
requirements. The message-passing test uses a separate two-location model. -/
namespace Noel.Tests.Progress

private abbrev Graph := List (String × List (String × String))

private def edges (g : Graph) (s : String) := (g.lookup s).getD []

/-- Every reachable state has a simple path with at most `g.length` edges. -/
private def reachable (g : Graph) (start : String) (avoid : List String) : List String := Id.run do
  if avoid.contains start then return []
  let mut seen := [start]
  for _ in [:g.length] do
    for s in seen do
      for (_, t) in edges g s do
        unless avoid.contains t || seen.contains t do
          seen := t :: seen
  return seen

/-- A finite maximal failure ends in a deadlock. A fair infinite failure can
stay in a goal-free strongly connected component containing a cycle and an
internal edge for each continuously enabled fair action. Enabledness and
deadlock are measured in the original graph, including edges to the goal. -/
private def mustReach (g : Graph) (start : String) (goal fair : List String) : Bool := Id.run do
  let pending := reachable g start goal
  if pending.any (fun s => (edges g s).isEmpty) then return false
  for seed in pending do
    let component := (reachable g seed goal).filter fun s =>
      (reachable g s goal).contains seed
    let internal := component.flatMap fun s =>
      (edges g s).filterMap fun (a, t) => if component.contains t then some a else none
    let continuous := fair.filter fun a =>
      component.all fun s => (edges g s).any (fun e => e.1 == a)
    if !internal.isEmpty && continuous.all internal.contains then return false
  return true

private def polling : Graph := [
  ("start", [("reader", "start"), ("writer", "hidden")]),
  ("hidden", [("reader", "hidden"), ("propagate", "visible")]),
  ("visible", [("reader", "done")]), ("done", [])]

#guard (reachable polling "start" []).contains "done"
#guard !mustReach polling "start" ["done"] []
#guard !mustReach polling "start" ["done"] ["reader", "writer"]
#guard mustReach polling "start" ["done"] ["reader", "writer", "propagate"]

private def daemon : Graph := [
  ("start", [("main", "returned"), ("child", "start")]),
  ("returned", [("child", "returned")])]

#guard mustReach daemon "start" ["returned"] ["main", "child"]
#guard !mustReach daemon "start" [] ["main", "child"]

private def server : Graph := [
  ("idle", [("client", "request")]),
  ("request", [("server", "reply"), ("client", "request")]),
  ("reply", [("client", "idle")])]

#guard mustReach server "request" ["reply"] ["server"]
#guard !mustReach server "request" ["reply"] []
#guard !mustReach server "idle" [] ["server"]

-- Intermittent enabledness and a continuously enabled nondeterministic action.
#guard !mustReach [("on", [("switch", "off"), ("worker", "done")]),
  ("off", [("switch", "on")]), ("done", [])] "on" ["done"] ["worker"]
#guard !mustReach [("pending", [("worker", "pending"), ("worker", "done")]),
  ("done", [])] "pending" ["done"] ["worker"]
#guard !mustReach [("blocked", [])] "blocked" ["done"] ["worker"]
#guard mustReach [("only", [("go", "done")]), ("done", [])] "only" ["done"] []

/-- Enumerate the six interleavings of two ordered writes and two ordered
reads. A release flag carries the data timestamp. An acquire reading the flag
imports that lower bound. With `latest` each read observes the latest write. -/
private def messages (release acquire : Bool) (latest := false) : List (Nat × Nat) :=
  [(0, 0), (0, 1), (1, 0), (1, 1)].filter fun (flag, val) => Id.run do
    for dataWrite in [:4] do
      for flagWrite in [dataWrite + 1:4] do
        let [flagRead, dataRead] := (List.range 4).erase dataWrite |>.erase flagWrite
          | continue
        let flagMax := if flagWrite < flagRead then 1 else 0
        let dataMax := if dataWrite < dataRead then 1 else 0
        let lower := if release && acquire then flag else 0
        if latest then
          if flag == flagMax && val == dataMax then return true
        else if flag ≤ flagMax && lower ≤ val && val ≤ dataMax then return true
    return false

private def ordered := [(0, 0), (0, 1), (1, 1)]
private def relaxed := [(0, 0), (0, 1), (1, 0), (1, 1)]

#guard messages false false true == ordered
#guard messages false false == relaxed
#guard messages true false == relaxed
#guard messages false true == relaxed
#guard messages true true == ordered

end Noel.Tests.Progress
