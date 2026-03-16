INFORMAL PROOF:

Goal: Show that if `W Γ e n = .ok (S, ae, n')`, then every free type variable α in `ae.tyOf` satisfies `n ≤ α`.

## Counterexample

The original statement (without preconditions) is FALSE.

Counterexample:
  Let Γ = {x ↦ mono (Ty.var 0)}, e = fvar "x", n = 1.
  W looks up x, finds scheme `mono (Ty.var 0)`, instantiates it (no-op for mono),
  returning ae with ae.tyOf = Ty.var 0.
  Then freeVars = {0}, but 1 ≤ 0 is false.

## Statement Fixed

The statement was split into two parts:

1. `W_tyVarsBounded_weak` (disjunctive, propagates through abs/quant):
   ```
   theorem W_tyVarsBounded_weak
       (hfreshVars : ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, α < n)
       (hfreshOps : ∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.vars, α < n)
       (h : W Γ e n = .ok (S, ae, n')) :
       ∀ α ∈ ae.tyOf.freeVars, n ≤ α ∨ α ∈ Scheme.freeVarsCtx Γ
   ```

2. `W_tyVarsBounded` (strong, derived from weak + hctxFreeVars):
   ```
   theorem W_tyVarsBounded
       (hfreshVars : ...) (hfreshOps : ...)
       (hctxFreeVars : ∀ α ∈ Scheme.freeVarsCtx Γ, n ≤ α)
       (h : W Γ e n = .ok (S, ae, n')) :
       ∀ α ∈ ae.tyOf.freeVars, n ≤ α
   ```

The disjunctive form propagates through abs/quant because:
- In abs case, Γ' = Γ.addVar x (mono (Ty.var n)), counter = n+1
- freeVarsCtx Γ' includes n (from mono (Ty.var n))
- IH gives: n+1 ≤ α ∨ α ∈ freeVarsCtx Γ'
- If n+1 ≤ α: then n ≤ α ✓
- If α ∈ freeVarsCtx Γ': either α ∈ freeVarsCtx Γ ✓ or α = n, and n ≤ n ✓

## Cascading changes

Adding preconditions to W_tyVarsBounded required adding the same to:
- W_rangeDisjoint (now sorry'd, was proved)
- W_domDisjoint (now sorry'd, was proved)
- W_ctxCompat (now sorry'd, was proved)
- W_sound_alt (updated signature)

The old proofs of W_rangeDisjoint, W_domDisjoint, W_ctxCompat need to be adapted
to pass the new preconditions through recursive calls. The proof structure is the same;
only the IH calls need extra arguments.

## Proof sketch for W_tyVarsBounded_weak

By fun_induction on W:
- fvar: ae.tyOf = (σ.instantiate n).1. Free vars are fresh vars ≥ n (left) or
  scheme free vars ∈ freeVarsCtx Γ (right).
- op: Same as fvar.
- const: No free vars, vacuous.
- abs: ae.tyOf = Ty.arrow (S₁.apply (Ty.var n)) ae₁.tyOf.
  - S₁.apply (Ty.var n): free vars ⊆ {n} ∪ substFreeVars S₁. n ≥ n (left).
    substFreeVars S₁: by IH of W_rangeDisjoint (needs fixing), all ≥ n+1 (left).
  - ae₁.tyOf: by IH, free vars are ≥ n+1 (left) or ∈ freeVarsCtx Γ' (right).
    If ∈ freeVarsCtx Γ': either ∈ freeVarsCtx Γ (right) or = n (left, n ≤ n).
- app: ae.tyOf = S₃.apply (Ty.var n₂). Similar analysis using unify_rangeDisjoint.
- ite/eq: ae.tyOf = .bool or similar. Trivial or similar to app.
- quant: ae.tyOf = .bool. Trivial.

## Lessons Learned

- The `∀ α ∈ Scheme.freeVarsCtx Γ, n ≤ α` precondition does NOT propagate through
  abs/quant because mono (Ty.var n) has free var n and n+1 ≤ n is false.
- The disjunctive conclusion `n ≤ α ∨ α ∈ freeVarsCtx Γ` DOES propagate.
- W_tyVarsBounded has a circular dependency with W_rangeDisjoint. The disjunctive
  form may help break this, or they may need to be proved together.
