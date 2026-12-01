# A formal proof of Kruskal's uniqueness theorem for three-way tensors

*Draft v0.3.1 — 2026-12-01. §4 re-derived at the final pin (`006b815`: 57 modules, 1,771 jobs, the
layer-10 bridge module); v0.3.1 differs from v0.3 only in §4 — the battery's tamper control now accepts
the gate's declaration count, so the script runs unmodified at this pin. Independent review (layer 12)
dispositioned; §2 and §3.5 corrected where the review found the text describing the wrong declaration;
§5 wording aligned with the prior-art record. Blind re-formalisation (layer 13) passed; layers 11–13
re-checked on this final text.*

## Abstract

We give a machine-checked proof, in Lean 4 with Mathlib, of Kruskal's uniqueness theorem for
three-way tensors: if two `r`-term decompositions of the same tensor agree, with `r ≥ 2`, and the
three factors of one of them have Kruskal ranks whose deficits sum to at most `r − 2`, then the
decompositions differ only by one common permutation of the `r` summands and invertible per-summand
scalars whose product is `1`. The development follows the short proof of Rhodes, and consists of 57
modules (8,705 lines) — all of them in the default build target — whose two headline theorems depend
only on the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. To our knowledge this is the first formal proof of the theorem; the only prior
formalisation of the statement is a `ProofWanted` entry in the `atlas-lean` library, which we do not
use.

## 1. Introduction

### 1.1 The theorem

Let `M₁, M₂, M₃` be complex matrices with `r` columns and `κ₁, κ₂, κ₃` rows. Their triple product is the
three-way array

```
[M₁, M₂, M₃](j,k,l) = Σ_{i=1}^{r} M₁(j,i) · M₂(k,i) · M₃(l,i),
```

i.e. the sum of `r` rank-one tensors `M₁(:,i) ⊗ M₂(:,i) ⊗ M₃(:,i)`. The decomposition is the
three-way analogue of the singular value decomposition, and the question that makes it useful in
latent-variable statistics and signal processing is *when it is unique*: unlike the matrix case, it can
be unique without any orthogonality or genericity assumption.

Kruskal's answer is in terms of the **Kruskal rank** of a factor: the largest `k` such that every `k`
of its columns are linearly independent. If the three Kruskal ranks are `I₁, I₂, I₃`, uniqueness holds
whenever `I₁ + I₂ + I₃ ≥ 2r + 2` [Kruskal 1977]. Writing `Iᵢ = r − aᵢ`, the hypothesis is
`a₁ + a₂ + a₃ ≤ r − 2`, which is the form used below and in Rhodes' proof.

### 1.2 What is formalised

We formalise Rhodes' proof [Rhodes 2009], in the parametrisation of [Allman–Matias–Rhodes 2009,
Theorem 1]:

* **Corollary 2** — the case `a₁ = a₂ = 0` (two factors of full column rank): the two decompositions
  are essentially equal.
* **Theorem 3** — the general case `a₁ + a₂ + a₃ ≤ r − 2`, by induction on `r`, with Corollary 2 as the
  base case.

Both are stated for matrices over `ℂ` with an arbitrary number of rows, and both are proved with no
hypothesis beyond the ones displayed in §2. The development is in Lean 4 with Mathlib; §4 records the
gates.

### 1.3 What is not formalised

We do not formalise the statistical consequences of the theorem (generic identifiability of latent
class models, [Allman–Matias–Rhodes 2009, Theorem 4]), which need a Zariski-open/measure-zero layer.
Nor do we formalise the `k = 4` and higher-way generalisations. The statement formalised is exactly the
three-way uniqueness theorem.

## 2. Setup and statements

All definitions are in `Kruskal/Defs.lean`; the interface is deliberately small.

**The triple product** (`Kruskal/Defs.lean:24`):

```lean
def triple (M₁ : Matrix (Fin κ₁) (Fin r) ℂ) (M₂ : Matrix (Fin κ₂) (Fin r) ℂ)
    (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) : Fin κ₁ → Fin κ₂ → Fin κ₃ → ℂ :=
  fun j k l => ∑ i, M₁ j i * M₂ k i * M₃ l i
```

**Kruskal rank** (`Kruskal/Defs.lean:30`) — "at least `k`", so that the statement is monotone in `k`
for `k ≤ r` (for `k > r` there is no `k`-element subset, so the predicate holds vacuously and this
reading fails; the monotonicity lemma below carries `k ≤ r` for that reason):

```lean
def KRank (M : Matrix (Fin κ) (Fin r) ℂ) (k : ℕ) : Prop :=
  ∀ S : Finset (Fin r), S.card = k → LinearIndependent ℂ (fun i : S => M.col (i : Fin r))
```

**Type of a triple** (`Kruskal/Defs.lean:35`): `(M₁,M₂,M₃)` is of type `(r; a₁,a₂,a₃)` when `Mᵢ` has
Kruskal rank at least `r − aᵢ`.

```lean
def IsType (M₁ : Matrix (Fin κ₁) (Fin r) ℂ) (M₂ : Matrix (Fin κ₂) (Fin r) ℂ)
    (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) (a₁ a₂ a₃ : ℕ) : Prop :=
  KRank M₁ (r - a₁) ∧ KRank M₂ (r - a₂) ∧ KRank M₃ (r - a₃)
```

**Essential equality** (`Kruskal/Defs.lean:41`): the two triples differ by one permutation of the `r`
summands, common to all three factors, and nonzero scalars whose product is `1`.

```lean
def EssentiallyEqual (M₁ : Matrix (Fin κ₁) (Fin r) ℂ) (M₂ : Matrix (Fin κ₂) (Fin r) ℂ)
    (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) (N₁ : Matrix (Fin κ₁) (Fin r) ℂ)
    (N₂ : Matrix (Fin κ₂) (Fin r) ℂ) (N₃ : Matrix (Fin κ₃) (Fin r) ℂ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin r)) (D₁ D₂ D₃ : Fin r → ℂ),
    (∀ i, D₁ i ≠ 0) ∧ (∀ i, D₂ i ≠ 0) ∧ (∀ i, D₃ i ≠ 0) ∧
      (∀ i, D₁ i * D₂ i * D₃ i = 1) ∧
      (∀ (j : Fin κ₁) (i : Fin r), N₁ j (σ i) = M₁ j i * D₁ i) ∧
      (∀ (k : Fin κ₂) (i : Fin r), N₂ k (σ i) = M₂ k i * D₂ i) ∧
      (∀ (l : Fin κ₃) (i : Fin r), N₃ l (σ i) = M₃ l i * D₃ i)
```

**Theorem 3** (`Kruskal/Statements.lean:39`), Kruskal's theorem in Rhodes' parametrisation:

```lean
theorem kruskal_identifiability {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ} (hr : 2 ≤ r)
    (M₁ : Matrix (Fin κ₁) (Fin r) ℂ) (M₂ : Matrix (Fin κ₂) (Fin r) ℂ)
    (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) (N₁ : Matrix (Fin κ₁) (Fin r) ℂ)
    (N₂ : Matrix (Fin κ₂) (Fin r) ℂ) (N₃ : Matrix (Fin κ₃) (Fin r) ℂ)
    (h : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ ≤ r - 2)
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) :
    EssentiallyEqual M₁ M₂ M₃ N₁ N₂ N₃ :=
  StageE8Close.kruskal_general hr M₁ M₂ M₃ N₁ N₂ N₃ h hsum heq
```

**Corollary 2** (`Kruskal/Statements.lean:26`) is the special case `a₁ = a₂ = 0`, with `a₃` fixed at
`r − 2` — so the third factor's Kruskal-rank requirement is exactly the threshold `2` of the prose form,
not a free `a₃`. It is stated separately because it is the base case of the induction and is used on its
own.

Two remarks on the formal statements. First, `hr : 2 ≤ r` is carried explicitly: the `r = 1` case is
not Corollary 2, it is the rank-one case, and the induction never needs it. Second, `KRank` is a
*lower* bound ("every `k` columns are independent"), so `IsType … a₁ a₂ a₃` with a larger `aᵢ` asks for
a smaller Kruskal rank — a **weaker** hypothesis; the monotonicity lemma `Kruskal.StageENormalize.IsType.mono` is what lets the
normalisation step in §3 raise the `aᵢ` freely. The development uses the in-tree
`Kruskal.KRank.mono` (`Action.lean:152`), and the bridge module states the same fact for a reader who has
only §2 (`Kruskal.Bridge.krank_mono`); that form needs `k ≤ r` explicitly, since without it the statement
is false (`Kruskal.Bridge.krank_mono_needs_le`): for `k > r` no `k`-subset exists, so `KRank` holds
vacuously.

## 3. How the proof goes

The proof has four layers. Each is a separate module family; the numbering below is the order in which
they were built, not the order of the paper's argument.

### 3.1 Corollary 2

`Kruskal/Corollary2.lean:220` (`corollary2_proof`), in the type `(0,0,r−2)`: the first two factors have
full column rank `r`, the third has Kruskal rank `2`. Flattening the tensor in the first mode turns the
hypothesis into an equality of two sums of `r` outer products for every row `j` of the first factor,

`∑ᵢ M₁(j,i)·(M₂(:,i) ⊗ M₃(:,i)) = ∑ᵢ N₁(j,i)·(N₂(:,i) ⊗ N₃(:,i))`.

Full column rank of the second factor makes the `r` outer products linearly independent, and pairwise
independence of the third factor's columns (`KRank M₃ 2`) makes them the only rank-one lines in their
span; hence every `N`-outer product is a nonzero multiple `tᵢ` of a permuted `M`-outer product, and
independence forces `M₁(j,i) = N₁(j, σ i)·tᵢ` for every `j`. The remaining two factors follow with the
same scalars.

### 3.2 The index set

`Kruskal/IndexSet*.lean` (Stages D1–D12). Rhodes' Lemma 1 produces a set `I` of columns on which the
first factor's span is *the same* for the two decompositions after projecting on the third factor:
there is `J` with `1 ≤ |J| ≤ r − aᵢ − 2` and `span(Mᵢ·J) = span(Nᵢ·σJ)`, in one of the three modes.
This is `exists_index_set_full` (`Kruskal/IndexSetFinal.lean`). It is the technical heart of the paper:
the projection `Π₃`, Lemma 1 on the projected matrix, the counting bound
`|I| ≤ ⌊(r − a₁ − a₂)/2⌋`, and the algebraic swap of equations (4)–(5).

### 3.3 Normalisation, the reduction, and the induction

The induction runs on two predicates; the declarations on the trust path are the `StageE8Close` ones
(`core_step`, `gen_sorted`, `gen_step` at `Kruskal/StageE8Close.lean:139,150,166`), from which `Kruskal/Statements.lean` re-exports the final theorem as `kruskal_identifiability`. `Gen r` is Theorem 3 at `r` columns with the hypothesis `a₁+a₂+a₃ ≤ r−2`; `Core r` is the
normalised case `a₁+a₂+a₃ = r−2`, `a₁ ≤ a₂ ≤ a₃`, `1 ≤ a₂`.

* **Normalisation** (`gen_step`, `gen_sorted`). Swapping factors (`IsType.swap12/13/23`) puts the
  deficits in order. If `a₂ = 0` then `a₁ = 0` as well, `IsType.mono` weakens the type to
  `(0, 0, r−2)`, and the case is Corollary 2. Otherwise `IsType.mono` raises `a₃` to `r−2−a₁−a₂`, so the
  deficit sum is exactly `r−2`, and `Core` applies.
* **The index set** (`core_step`): `exists_index_set_full` returns one of three matching claims, for
  the pair `(M₁,N₁)`, `(M₂,N₂)` or `(M₃,N₃)`. Mode 1 is the real work; modes 2 and 3 are transported by
  the factor swaps, which carry both the type and the conclusion.
* **The reduction** (`reduce_mode1'`, `Kruskal/StageE7Induction.lean`, cited for the reduction, the
  predicate `Gen` and the factor swaps only — that file contains a superseded draft with a `sorry`, and
  its copy of the general statement depends on `sorryAx`; `StageE8Final.lean` contains no `sorry` of its
  own but its copy of the general statement depends on `sorryAx` transitively. Both files are in the
  default build target. `StageE8Final` is imported by nothing on the trust path; `StageE7Induction` is
  imported by `StageE8Close`, which uses its `Gen`, `reduce_mode1'` and `IsType.swap*`, and it is its
  `lift_trimmed` `sorry` and the declarations depending on it that are out of reach). From a matching pair it builds `s = |J|`, a permutation `ρ`
  bringing `J` to the front, a projection `P₁` whose kernel is exactly the span of the first `s`
  columns of `ρM₁` (this is where the projected factor enters, and why the mode-1 clause needs separate
  work), and an injection `e'` of the remaining `r−s` columns of the `N` side. Deleting the first `s`
  columns produces an instance of size `r−s` with type `(a₁, max 0 (a₂−s), max 0 (a₃−s))`, equal
  triples, and the bound `a₁ + max 0 (a₂−s) + max 0 (a₃−s) ≤ (r−s)−2`; it also returns
  `s + a₁ ≤ r` and `s ≤ a₂+a₃`. Since `r−s < r`, the inductive hypothesis applies to it.

What remains is the **lift**: from "essentially equal on the reduced instance" back to the original `r`
columns. The `s` deleted columns are not seen by the inductive hypothesis at all.

### 3.4 The lift, and what it actually needs

The lift is where the paper's last paragraph lives ("all but the `j`-th columns are identical, and
`m₃ⱼ = n₃ⱼ`, hence …"). Formalising it revealed that the argument is sharper than the prose suggests:

* The reduced instance gives a match on all `r − s` *tail* columns with scalars whose product is
  `1` (`tail_match`): modes 2 and 3 in the raw frame, mode 1 only after the projection `P₁`. The raw
  mode-1 tail clause is delivered separately (`mode1_tail_of_gen`), because the reduced instance
  constrains the projected factor and nothing else.
* Matching the `s` deleted columns one at a time is index bookkeeping rather than new mathematics
  (`StageE8BlockIter`), **once one matched column triple per deleted column is available** and given
  Kruskal rank at least `2` in one mode: the step `t → t+1` needs `KRank M₂ 2` to keep the matching
  injective, and the tree proves it fails without that hypothesis (`not_stepWithoutKRank`,
  `Kruskal/StageE8BlockIter.lean:190`).
* And that triple comes from the inductive hypothesis itself, at the instance obtained by re-running
  the reduction in the frame where the column in question is a tail column. This is exactly the
  paper's "repeat with `i = 3`" (`seed_of_gen`, `deleted_block_match_closed`).
* The remaining piece was the *closed* form of the statement: if a correspondence is known on all
  columns but one, the last column is forced. That is `essentiallyEqual_of_all_but_one`, and it is
  where the Kruskal-rank hypotheses do their work.
* The block correspondence and the tail correspondence are then glued into one permutation and one
  scaling family (`essentiallyEqual_of_block_columns`) and pulled back through `ρ`
  (`EssentiallyEqual.compCols_iff`).

The last structural finding is worth stating separately, because it is not visible in the prose: the
induction only ever needs **one** matched column pair. In the normalised setting (`2 ≤ r`, the deficit
sum exactly `r − 2`), one pair matched on modes 2 and 3 with nonzero scalars, together with the inductive hypothesis, is
enough: `ee_of_singleton_tail` (`Kruskal/StageE8Seed.lean:44`) takes that pair and the hypothesis and
performs the case split itself, routing the case of two vanishing `aᵢ` to Corollary 2. The side conditions `1 ≤ a₂` and
`1 ≤ r − a₂ − 2` are those of the intermediary `essentiallyEqual_of_bridge_hyps`
(`Kruskal/StageE8Mode2Raw.lean:297`), not of `ee_of_singleton_tail`. Everything else in the lift is
bookkeeping around that pair. (This is what made the index-set machinery dispensable *on the lift's
path*: it starts the induction, but it does not have to survive it.)

### 3.5 Four places where the formal argument had to repair the prose route

We record these because they are the difference between "the paper's proof" and "a proof":

1. **The small-line count.** The prose step bounding a dimension by `a₃` is false at
   `(a₁,a₂,a₃) = (1,1,1)`; the paper's argument is rescued by the fact that the index set `S` excludes
   two independent columns of `Π₃M₃`. The count on the proof path (`StageD10G.small_line`,
   `IndexSetCasePosData.lean:66`) is obtained from a non-parallel pair inside the deleted set and carries
   no dimension bound. The variant that does assume `finrank W ≤ a₃` is
   `StageD10.exists_small_line_pos` (`IndexSetCasePosSetup.lean:59`), which is sorry-free; the `sorry` in
   that abandoned file is in a *different* declaration, `StageD10.exists_index_set_casePos_stage`
   (`IndexSetCasePosSetup.lean:90`, `sorry` at `:165`), which is off the trust path. Note that
   `StageD10.exists_index_set_casePos` (`IndexSetCasePos.lean:22`) is a third, unrelated declaration: it
   is sorry-free and on the path.
2. **The projected mode.** The reduced instance's essential equality constrains the *projected* first
   factor, not the first factor. The prose silently identifies them; the formal proof does not, and
   obtains the projection-free clause separately (`mode1_tail_of_gen`).
3. **A kernel correction.** In mode 2 the correspondence is determined only modulo the line spanned by
   the excluded column, so the natural statement carries a correction term `c·col`. Killing it is a
   genuine lemma (`rank_one_core`), driven by the Kruskal ranks of the *other two* modes — not, as one
   might guess, by the rank of the mode carrying the correction.
4. **A false converse.** "Deleting the first column of two essentially equal triples preserves
   essential equality" is false; the true statement needs the permutation to fix that column. The
   false version is recorded as a counterexample in the tree.

## 4. Verification

The development is checked by the Lean kernel. At the pin (commit `006b815`) the default build target
covers **all 57 modules**: `lake build` finishes with `Build completed successfully (1771 jobs).` and
exit 0, so the superseded modules that earlier drafts left out of the target are compiled as well.

| gate | result |
|---|---|
| `lake build` (default target) | 1,771 jobs, exit 0, 57 of 57 modules |
| axioms of `corollary2` | `[propext, Classical.choice, Quot.sound]` |
| axioms of `kruskal_identifiability` | `[propext, Classical.choice, Quot.sound]` |
| `gate.sh` | `PASS (12 declarations, standard axioms only)` |
| `sorryAx` reachable from either headline theorem | no |
| tree size | 57 modules, 8,705 lines |

The house verification battery was run on the earlier commit `9a99722` (the proof-complete tree, before
the bridge module). Its report is `REPORT_STAGE_P_JACK.md`, shipped with the deposit; the table below is
that report's verdict table, with the rows this paper adds (the pin's gate count, layer 10) marked. At the
pin, layers 1, 2 and 3 were re-run in full on both machines and layer 11 re-run whole; layers 4–7 and 9
were **not** re-run after the bridge module was added. The battery's tamper control had asserted the
two-declaration gate line of `9a99722`; at the pin, where `gate.sh` reports twelve declarations, that
assertion was false and the script stopped (exit 2) before planting any defect. Stage Z fixed the control
to accept the gate's declaration count — a one-line change to `tests/tamper.sh`, the only difference
between this pin and `c5fca6a` — and the script then runs unmodified: **all six planted defects are
rejected and the tree is byte-identical afterwards**, on both machines (66 seconds on the first). The
script and its output ship with the deposit.

| layer | result |
|---|---|
| 1 `gate.sh` | `PASS (2 declarations, standard axioms only)` at `9a99722`; at the pin, `PASS (12 declarations, standard axioms only)` on both machines |
| 2 `tests/tamper.sh` (recorded at `9a99722`, re-run at the pin with the Stage-Z control) | six planted defects, all rejected: a deleted hypothesis, a changed Kruskal-rank bound, a lemma replaced by `sorry`, a spurious axiom (used and unused), a weakened conclusion, an altered scalar condition; the tree is byte-identical before and after |
| 3 baseline build | 56 of 56 files ok at `9a99722`; 57 of 57 modules build at the pin |
| 4 conclusion mutations | 337 theorems, 655 mutants, 612 rejected (610 by an error, 2 by timeout), 43 survived, 0 unattributed |
| 5 contradiction probe | 0 contradictory hypothesis sets, 286 probed, 51 without hypotheses |
| 6 hypothesis ablation | 833 hypotheses needed, 90 unused, 0 skipped, 0 timeout, 0 bad controls |
| 7 unused-variable linter | 0 warnings in 56 files (library); the kernel build itself prints 19 unused-variable warnings, which overlap the 90 unused hypotheses without being contained in them |
| 8 satisfiability | 0 certified of 0 attempted — the layer was configured empty, so it gives no evidence either way |
| 9 definition-bridge inventory | 35 locally-defined notions, 1 bridged, 34 without a bridge at `9a99722` |
| 10 definition bridges | `PASS`: `Kruskal/Bridge.lean` ties `triple`, `KRank` and `EssentiallyEqual` to Mathlib vocabulary (rank-one sum, slice as matrix product, essential equality implies equal tensor, K-rank one iff no zero column, K-rank monotonicity) and ties the deficit form of the type hypothesis to Kruskal's `I₁+I₂+I₃ ≥ 2r+2` (`isType_sum_iff` is arithmetic on the `aᵢ`; no bridge theorem mentions `IsType` itself); the gate's declaration count rises from 2 to 12 |

**The 43 surviving mutants.** Two of them are on the trust path — `StageD10G.small_line` and
`StageE8Bridge.one_lt_r` — and in both cases the lemma that uses the mutant fails to build, so the
mutation is caught downstream; the other 41 are off the path (drafts, counterexample lemmas, dead
lemmas). No surviving mutant is a genuine hole in the development. The two timeouts are kills, not
survivors, on `image_fiber` and `exists_projection_mode1_fixed`. The mutation table names 13 declarations over 12 distinct
names (`small_line` appears twice); all are auxiliary. One of them, `StageD10G.small_line`, is the counting
lemma §3.5(1) discusses as the one on the proof path; the paper states no theorem about any of them.

**`sorry`s.** Ten superseded declarations carry tactic `sorry`s, in nine D- and E-stage files (eight of
those files are imported by on-path modules; it is the ten declarations, not the files, that are
superseded). All nine files are now
in the default build target, so `lake build` prints the warnings for them; ten constants use `sorryAx`,
and every one of them is off the trust path. `gate.sh` reports nine because its walk imports only the
modules the headline statements need; the tenth, `Kruskal.StageD10D.exists_index_set_casePos` in
`Kruskal/IndexSetCasePosFinal.lean`, is outside that closure, and a walk over the whole tree finds all
ten. Nineteen constants depend on `sorryAx` transitively (the ten users plus nine that use them, in ten
modules including the superseded `StageE8Final`); none is reachable from either headline theorem (the
second machine's whole-tree walk, `REPORT_JOHN_Q2.md`).

**Unused hypotheses.** The 90 unused hypotheses sit on at least 32 distinct declarations (the report
counts 31 distinct short names, but two different declarations share the name
`exists_index_set_casePos`): the largest groups are declarations the final route does not use (the
Stage-D index set, `lift_trimmed`, `deleted_block_match`) and several internal lemmas one of whose
hypotheses is supplied by another. No hypothesis of either headline theorem is unused — but the ablation
tests only hypotheses that contain a relation symbol, so the predicate hypothesis `IsType … a₁ a₂ a₃` of
both headline theorems was never ablated; what is shown needed is `hr` and `heq` for Corollary 2, and `hr`, `hsum` and `heq` for Theorem 3.

The tree was also rebuilt and re-checked on a second machine (macOS, its own Mathlib checkout at
`0df444a360`, whose oleans were reused rather than recompiled; in the from-scratch copy the transitive
dependencies were re-cloned at the manifest revisions and rebuilt), twice: at
`9a99722`, where the run found the six out-of-target modules and confirmed they compile when named
explicitly, and again at the pin, from sources byte-identical to all 57 files of this tree
(`sha256` per file). At the pin that machine reproduces `Build completed successfully (1771 jobs).`,
`bash gate.sh` = `PASS (12 declarations, standard axioms only)` with `project axiom declarations: 0`,
the same two root axiom lines, standard axioms for all ten bridge declarations, both root signatures
equal to §2, and an independent whole-tree walk — written from scratch there, not the shipped one —
finding the same 10 `sorryAx` users, 0 of them reachable from either root, over an environment of
57 modules. A build from an empty `.lake` on the second machine reports 1,778 jobs; the seven-job difference from the
in-place figure was not tracked down. The 1,771 figure is the in-place incremental build. The 57 modules
were compared file by file between the two machines (`sha256`, and the 57-line list ships in the deposit) and match
byte for byte.

What the battery does **not** establish: that the formal statements mean what the prose in §1 says.
Layers 1–9 check that the proofs are accepted, use only the three standard axioms, use their hypotheses
and conclude what is stated; they do not compare the statements with the prose. That is the job of the
definition bridges (layer 10, now reported above), the name and line anchors (layer 11, re-run by the controller on this final text: the checker reports
`0 failure(s) across 11 line anchors, 5 code blocks`, and its output ships as namecheck_v03.txt), the
independent prose-versus-code review (layer 12, `REVIEW_JOHN_S.md`, shipped with the deposit) and the
blind re-formalisation (layer 13), together with the author's hand check. This paper does not claim
more.

## 5. Prior art

Searches were run at the pre-formalisation gate (2026-11-29) and re-run for this paper on 2026-12-01; the
record with hit counts and dates is `PRIOR_ART_2026-12-01.md`, shipped with the deposit.

**The only prior formal artefact of the statement** is `facebookresearch/atlas-lean`,
`WantedExt/Biology/ComputationalBiology/KruskalIdentifiabilityWanted.lean` (7,062 bytes, blob
`577b75cb`): a `theorem_wanted kruskal_identifiability` marked `ProofWanted`, with no proof, no branch
and no pull request. The repository's pull requests and issues matching "Kruskal" are Kruskal–Wallis
statistics and minimum-spanning-tree ports; nothing claims identifiability as of 2026-12-01. The atlas
statement is over `ℝ`, indexes **rows**, and uses Kruskal ranks that are *exactly* `I` with
`I₁+I₂+I₃ ≥ 2r+2`; ours is over `ℂ`, indexes **columns**, and uses lower bounds in the deficit form
`a₁+a₂+a₃ ≤ r−2`. It is the same theorem in a different parametrisation; we neither import nor use that
file, and this paper makes no claim about the equivalence of the two formal statements.

**Searches.** GitHub code search for `Kruskal language:Lean` returns 231 files — Kruskal's
minimum-spanning-tree theorem, Kruskal–Katona, Kruskal–Wallis, and the atlas wanted file above — and no
uniqueness proof for tensor decompositions. `"trilinear decomposition" language:Lean` returns 3
files (one atlas module, one `CBirkbeck/AINTLIB` file, and the wanted file), `"CP decomposition" language:Lean`
3 unrelated files, `KruskalIdentifiability` 2 (the wanted file and an index of it). In Mathlib
(`0df444a360`) all 7 hits are Kruskal–Katona and compression material (`Compression/UV.lean`,
`Colex.lean`) plus two documentation entries (`docs/1000.yaml`, `docs/overview.yaml`). On
GitHub, `"tensor decomposition" language:Lean` returns 193 files; the five inspected are
coding-theory and quantum-information developments that neither state nor use Kruskal's theorem, and
the rest were not inspected. Isabelle:
67 hits, all the AFP minimum-spanning-tree development and union-find proofs. Lean work on
*identifiability* (745 hits: structural-equation models, phylogenetics, graphical models, admixture)
does not state or use Kruskal's theorem. Rocq, HOL Light and Mizar: nothing found.

**Mathematics.** The sources are Kruskal (1977), Allman–Matias–Rhodes (2009, Theorem 1) and Rhodes
(2009), whose proof is the one formalised here. Two newer mathematical results are related and neither
is formalised: Bhargava's elementary constructive proof for general `m`-way tensors (ICALP 2026, ECCC
TR26-073) and Koiran's overcomplete uniqueness theorem
(arXiv:2404.07801), which has weaker hypotheses and a different conclusion. We have not attempted either.

**Coverage limits.** GitHub code search covers indexed default branches only, so private work, forks and
unindexed mirrors are invisible; the AFP was searched through its GitHub mirror, not its own search
page; Rocq, HOL Light and Mizar were covered by web search only. To our knowledge this is the first
formal proof of the theorem; we claim no priority over the mathematics.

## 6. Acknowledgements and use of AI

A large-language-model AI assistant was used to write the Lean proofs and the Python checking scripts,
to run the prior-art searches, the numerical checks and the verification battery, and to draft this
paper. The author directed the work, reviewed the paper and checked each numbered statement against its
informal counterpart by hand. Every proof is checked by the Lean kernel, and the author takes
responsibility for all content.

## References

* J. B. Kruskal, *Three-way arrays: rank and uniqueness of trilinear decompositions, with application to
  arithmetic complexity and statistics*, Linear Algebra Appl. 18 (1977) 95–138.
* E. S. Allman, C. Matias, J. A. Rhodes, *Identifiability of parameters in latent structure models with
  many observed variables*, Ann. Statist. 37 (2009) 3099–3132.
* J. A. Rhodes, *A concise proof of Kruskal's theorem on tensor decomposition*, arXiv:0901.1796.
* V. Bhargava, *An algorithmic proof of Kruskal's tensor decomposition theorem*, ICALP 2026; ECCC
  TR26-073.
* P. Koiran, *An efficient uniqueness theorem for overcomplete tensor decomposition*, arXiv:2404.07801
  (2024).
