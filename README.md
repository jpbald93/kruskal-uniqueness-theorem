# A formal proof of Kruskal's uniqueness theorem for three-way tensors

Lean 4 / Mathlib formalisation accompanying the paper in [`PAPER.md`](PAPER.md)
(typeset: [`paper.pdf`](paper.pdf)).

The main results — Kruskal's identifiability theorem (`kruskal_identifiability`) and its
corollary for the `2 × 2 × 2` case (`corollary2`) — are proved in full and depend only on the three
standard axioms `[propext, Classical.choice, Quot.sound]`; no `sorryAx` and no project `axiom` is
reachable from either. Ten superseded draft modules off the proof path still carry `sorry`s, which the
build prints as warnings and the gate checks are unreachable.

## Layout

| path | what it is |
|---|---|
| `Kruskal/` | the development: 57 modules, 8,705 lines |
| `Kruskal.lean` | the default build target |
| `checks/` | axiom report (`Axioms.lean`) and the `sorryAx` dependency walk (`Walk.lean`) |
| `gate.sh` | the trust gate: builds, then requires 12 declarations (the two theorems and 10 definition bridges) on the three standard axioms, no reachable `sorryAx`, no project axioms; prints `PASS (12 declarations, standard axioms only)` or `FAIL: …` |
| `tests/tamper.sh` | planted-defect battery: six defects, each of which must be rejected, with the tree byte-identical afterwards |
| `PIN.md` | exact toolchain, Mathlib revision, dependency pins, job count, axiom lines |
| `PRIOR_ART_2026-12-01.md` | the prior-art record the paper's §5 quotes |
| `PAPER.md`, `paper.pdf` | the paper |

## Build and check

Requires [elan](https://github.com/leanprover/elan) with `leanprover/lean4:v4.33.1`.

```
lake build                                   # -> Build completed successfully (1771 jobs).
bash gate.sh 2>&1 | grep -E "^(PASS|FAIL)"   # -> PASS (12 declarations, standard axioms only)
bash tests/tamper.sh                         # -> TAMPER PASS — ALL TAMPERING TESTS REJECTED (6/6)
```

`lakefile.toml` as pinned uses a local `path` dependency for Mathlib (the machine the proof ran on).
On another machine, replace the `[[require]]` block with the git pin recorded in `PIN.md`:

```
[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "0df444a360eaa60ab8c11dca51a86af692955474"
```

then `lake update mathlib && lake exe cache get && lake build`. The first build also clones the eight
transitive dependency pins in `lake-manifest.json` and reports 1,778 jobs; later builds report 1,771.

## Scope

The formal statements are the paper's four definitions and two theorems; §3 of the paper records the
places where the informal argument had to be repaired to be formalised, and §4 the verification
performed (build, gate, mutation, contradiction, ablation, satisfiability, definition bridges, name
anchors, independent review, blind re-formalisation). The source paper that the route follows is not
included here; module comments refer to it only by line ranges.

## Citation

See [`CITATION.cff`](CITATION.cff).
