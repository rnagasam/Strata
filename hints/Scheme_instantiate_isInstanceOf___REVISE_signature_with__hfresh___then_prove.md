INFORMAL PROOF:

Goal: After adding a freshness hypothesis `hfresh : ∀ v ∈ σ.vars, v < n`, prove that the monotype produced by `σ.instantiate n` is an instance of `σ`. That is, `σ.isInstanceOf (σ.instantiate n).1`.

## Revised Signature

```lean
theorem Scheme.instantiate_isInstanceOf (σ : Scheme) (n : Nat)
    (hfresh : ∀ v ∈ σ.vars, v < n) :
    σ.isInstanceOf (σ.instantiate n).1
```

All call sites (in `W_ctxCompat` cases 1 and 2) must also be updated to supply `hfresh`. This likely requires threading a freshness invariant through `W_ctxCompat` (e.g., that `n` exceeds all type-variable indices in `Γ`).

## Why freshness is needed

Without `hfresh`, the theorem is false. Counterexample: `σ = ⟨[1, 0], Ty.con "p" [Ty.var 1, Ty.var 0]⟩`, `n = 0`. `instantiate` builds parallel substitution `[(1, Ty.var 0), (0, Ty.var 1)]` producing `Ty.con "p" [Ty.var 0, Ty.var 1]` (a swap). But `isInstanceOf` uses sequential `openAll` (via `foldl` of `Scheme.open`), and no ordering of sequential single-variable substitutions can produce a swap — the second substitution always captures the variable introduced by the first.

With `hfresh : ∀ v ∈ σ.vars, v < n`, all fresh variables `n, n+1, ...` are strictly above all bound variables, preventing capture.

## Approach

Provide the witness substitution (the same list `instantiate` builds internally) and prove `openAll` with that list equals `Scheme.mono` of the instantiated body. The core is a helper lemma by induction on `σ.vars`.

## Witness

`subst := σ.vars.mapIdx (fun i α => (α, Ty.var (n + i)))`

This is exactly the `S` that `Scheme.instantiate` constructs.

## Key Helper Lemma

```lean
private lemma openAll_mapIdx_eq (vars : List Nat) (body : Ty) (n : Nat)
    (hfresh : ∀ v ∈ vars, v < n) :
    Scheme.openAll (vars.mapIdx (fun i α => (α, Ty.var (n + i))))
      ⟨vars, body⟩ =
    Scheme.mono ((vars.mapIdx (fun i α => (α, Ty.var (n + i)))).apply body)
```

## Proof of Helper (by induction on `vars`)

### Base case: `vars = []`

- LHS: `openAll [] ⟨[], body⟩ = ⟨[], body⟩ = Scheme.mono body`
- RHS: `Scheme.mono ([].apply body) = Scheme.mono body` (since `[].apply = Subst.id.apply = id`, using `Subst.id_apply`)
- Both sides equal. ✓

### Inductive case: `vars = α :: rest`

`hfresh` gives `α < n` and `∀ v ∈ rest, v < n`.

`mapIdx` on `α :: rest` produces:
```
(α, Ty.var n) :: rest.mapIdx (fun i β => (β, Ty.var (n + 1 + i)))
```

**Step 1: First open.**
`openAll` starts by applying `Scheme.open α (Ty.var n)` to `⟨α :: rest, body⟩`.
Since `α ∈ α :: rest`, this yields:
```
⟨(α :: rest).removeAll [α], body.substVar α (Ty.var n)⟩
```
Let `rest' := (α :: rest).removeAll [α]` (= `rest.filter (· ≠ α)`) and `body' := body.substVar α (Ty.var n)`.

**Step 2: Remaining opens.**
We now compute `openAll rest_S ⟨rest', body'⟩` where `rest_S = rest.mapIdx (fun i β => (β, Ty.var (n+1+i)))`.

Key observation: `openAll rest_S ⟨rest', body'⟩ = openAll rest_S ⟨rest, body'⟩`.

Justification: The only difference between `rest'` and `rest` is that `rest'` has all occurrences of `α` removed. For any entry `(β, τ)` in `rest_S` where `β = α`:
- In `⟨rest', body'⟩`: `β ∉ rest'`, so `open β τ` is a no-op.
- In `⟨rest, body'⟩`: `β = α ∈ rest`, so `open` removes `α` and does `body'.substVar α τ`. But `body' = body.substVar α (Ty.var n)` has no free occurrences of `α` (since `substVar` replaces all of them, and `Ty.var n` doesn't reintroduce `α` because `n > α` by `hfresh`). So `body'.substVar α τ = body'` — effectively a no-op on the body, and removing `α` from vars just brings us closer to `rest'`.

So after processing all `β = α` entries, both paths converge to the same state.

**Step 3: Apply IH.**
By the inductive hypothesis (with counter `n + 1` and freshness `∀ v ∈ rest, v < n + 1`, which follows from `∀ v ∈ rest, v < n`):
```
openAll rest_S ⟨rest, body'⟩ = Scheme.mono (rest_S.apply body')
```

**Step 4: Relate `Subst.apply` of cons to tail.**
We need: `((α, Ty.var n) :: rest_S).apply body = rest_S.apply (body.substVar α (Ty.var n))`.

This holds because:
- For `Ty.var m` where `m = α`: LHS gives `Ty.var n`; RHS gives `rest_S.apply (Ty.var n) = Ty.var n` (since `n` is not a key of `rest_S` — all keys are elements of `rest`, which are `< n`).
- For `Ty.var m` where `m ≠ α`: LHS gives `rest_S.apply (Ty.var m)` (by `Map.find?` skipping the head); RHS gives `rest_S.apply (Ty.var m)` (since `substVar` leaves `m` unchanged).

This sub-lemma (`Subst.apply_cons`) should be proved by induction on `Ty` using `Ty.ind'`, with `substVar_eq_apply_singleton` (already in the file) as a building block.

**Step 5: Combine.**
```
LHS = openAll rest_S ⟨rest', body'⟩
    = openAll rest_S ⟨rest, body'⟩           (Step 2)
    = Scheme.mono (rest_S.apply body')        (Step 3, IH)
    = Scheme.mono (((α, Ty.var n) :: rest_S).apply body)  (Step 4)
    = RHS
```

## Main Theorem Proof

```lean
theorem Scheme.instantiate_isInstanceOf (σ : Scheme) (n : Nat)
    (hfresh : ∀ v ∈ σ.vars, v < n) :
    σ.isInstanceOf (σ.instantiate n).1 := by
  simp only [Scheme.isInstanceOf, Scheme.instantiate]
  exact ⟨σ.vars.mapIdx (fun i α => (α, Ty.var (n + i))), openAll_mapIdx_eq σ.vars σ.body n hfresh⟩
```

## Sub-lemmas Needed

1. **`Subst.apply_cons`**: `((α, τ) :: S).apply body = S.apply (body.substVar α τ)` when `S.apply τ = τ`. Prove by `Ty.ind'` induction, unfolding `Subst.apply` and `Ty.substVar`, using `Map.find?` cons behavior.

2. **`openAll_removeAll_eq`**: `openAll rest_S ⟨vars.filter (· ≠ α), body⟩ = openAll rest_S ⟨vars, body⟩` when `α` does not appear free in `body` and fresh vars don't collide. (Or fold this reasoning into the main induction.)

3. **`substVar_idempotent`**: `(body.substVar α τ).substVar α τ' = body.substVar α τ` when `α ∉ τ.freeVars`. (Needed for the argument that re-opening α is a no-op on the body.)

## Key Tactics Likely Needed

- `simp [Scheme.isInstanceOf, Scheme.instantiate, Scheme.openAll, Scheme.open, Scheme.mono]`
- `exact ⟨witness, proof⟩` for the existential
- Induction on `σ.vars` (or a generalized list) with `Ty.ind'` for sub-lemmas
- `List.mapIdx_cons`, `List.removeAll`, `List.mem_cons` for list manipulation
- `Map.find?` unfolding for `Subst.apply` reasoning
- `omega` for arithmetic (`v < n → v ≠ n + i`)
- `substVar_eq_apply_singleton` (already proved in the file)

## Call-site Updates

The two call sites in `W_ctxCompat` (cases 1 and 2) currently use:
```lean
Scheme.instantiate_isInstanceOf σ n
```
After revision, they need:
```lean
Scheme.instantiate_isInstanceOf σ n hfresh_σ
```
where `hfresh_σ` proves all bound vars of `σ` are below `n`. This requires adding a freshness invariant to `W_ctxCompat` (e.g., that `n` exceeds all type variables in `Γ`), which is a natural property of the W algorithm's counter.
