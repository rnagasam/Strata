INFORMAL PROOF:

Goal: For any type scheme σ = ⟨vars, body⟩ and fresh-variable counter n, the monotype produced by `σ.instantiate n` is an instance of σ. That is, there exists a substitution list `subst` such that `σ.openAll subst = Scheme.mono (σ.instantiate n).1`.

Approach: Provide the witness substitution (the same one `instantiate` builds internally) and prove the resulting `openAll` equals `Scheme.mono` of the instantiated body. Proceed by induction on `σ.vars`.

Steps:
1. Unfold `Scheme.instantiate`: it builds `S := σ.vars.mapIdx (fun i α => (α, Ty.var (n + i)))` and returns `(S.apply σ.body, n + σ.vars.length)`. So `(σ.instantiate n).1 = S.apply σ.body`.

2. Unfold `Scheme.isInstanceOf`: we need `∃ subst, σ.openAll subst = Scheme.mono (S.apply σ.body)`. Use the same list `S` as the witness.

3. Base case (σ.vars = []): The mapIdx produces `[]`. `openAll [] ⟨[], body⟩ = ⟨[], body⟩ = Scheme.mono body`. Also `Subst.apply [] body = body` (identity). Both sides equal `Scheme.mono body`. ✓

4. Inductive case (σ.vars = α :: rest): The mapIdx list is `(α, Ty.var n) :: rest.mapIdx (fun i β => (β, Ty.var (n + 1 + i)))`.
   - `openAll` first applies `Scheme.open α (Ty.var n)` to `⟨α :: rest, body⟩`.
   - Since `α ∈ α :: rest`, `open` produces `⟨(α :: rest).removeAll [α], body.substVar α (Ty.var n)⟩`.
   - Assuming vars are distinct (no duplicate α in rest), `removeAll [α]` from `α :: rest` yields `rest`.
   - The remaining `openAll` with `rest.mapIdx (fun i β => (β, Ty.var (n + 1 + i)))` on `⟨rest, body.substVar α (Ty.var n)⟩` equals `Scheme.mono (...)` by the inductive hypothesis (applied to the scheme `⟨rest, body.substVar α (Ty.var n)⟩` with counter `n + 1`).

5. The key equation to close the inductive step: `S.apply body` where `S = (α, Ty.var n) :: rest_S` equals `rest_S.apply (body.substVar α (Ty.var n))`. This follows because applying a substitution `[(α, τ)] ++ rest` to `body` is the same as first substituting α then applying rest (when α doesn't appear in rest's range, which holds since fresh variables are used). The helper `substVar_eq_apply_singleton` already in the file relates `substVar` to singleton `Subst.apply`.

Key tactics likely needed:
- `simp [Scheme.isInstanceOf, Scheme.instantiate, Scheme.openAll, Scheme.open, Scheme.mono]` to unfold definitions
- `exact ⟨σ.vars.mapIdx fun i α => (α, Ty.var (n + i)), _⟩` to provide the witness
- Induction on `σ.vars` (or on the structure of the scheme)
- `substVar_eq_apply_singleton` to relate `open`'s `substVar` with `Subst.apply`
- Possibly `List.removeAll` / `List.mem_cons` lemmas for the vars-list bookkeeping
- `Scheme.openAll_mono` (already proved) for the base case where vars become empty
- May need a generalized auxiliary lemma that does induction on a list of vars while carrying the body, relating `openAll` of the mapIdx list to `Subst.apply` of that same list on the body

## Lessons Learned

The theorem is FALSE as stated. The root cause is a mismatch between parallel and sequential substitution.

### Verified Counterexample

σ = ⟨[1, 0], Ty.con "p" [Ty.var 1, Ty.var 0]⟩, n = 0

- `instantiate` builds S = [(1, Ty.var 0), (0, Ty.var 1)] and applies it in parallel:
  target = Ty.con "p" [Ty.var 0, Ty.var 1]

- `isInstanceOf` requires a witness W such that `openAll W σ = Scheme.mono target`, but openAll uses sequential `substVar` via `foldl`.

- #eval verified:
  - W = [(1, Ty.var 0), (0, Ty.var 1)] → body = Ty.con "p" [Ty.var 1, Ty.var 1] ✗
  - W = [(0, Ty.var 1), (1, Ty.var 0)] → body = Ty.con "p" [Ty.var 0, Ty.var 0] ✗

- Algebraic proof no witness exists: to clear both vars, we must open both 0 and 1. In either order, the second `substVar` captures the fresh variable introduced by the first, collapsing both components to the same variable.

### Fix suggestion

Add a freshness precondition like `∀ α ∈ σ.vars, ∀ i < σ.vars.length, n + i ≠ α`, or change `isInstanceOf` to use parallel substitution. In the W algorithm, the counter n is always fresh enough, so the precondition would hold at all call sites.

## Counterexample

Verified in Lean 4 in `Soundness.lean`. The theorem `cex_neg` proves:

```
¬ cex_σ.isInstanceOf (cex_σ.instantiate 0).1
```

where `cex_σ = ⟨[1, 0], Ty.con "p" [Ty.var 1, Ty.var 0]⟩`.

The proof uses an inductive invariant `CexReach` that tracks all reachable schemes from `cex_σ` via `Scheme.open`, and shows none equal `Scheme.mono cex_target`. The key insight: `substVar α (Ty.var β)` never produces `Ty.var α` when `α ≠ β`, so sequential substitution via `openAll` cannot reproduce the variable-swapping effect of parallel `Subst.apply`.
