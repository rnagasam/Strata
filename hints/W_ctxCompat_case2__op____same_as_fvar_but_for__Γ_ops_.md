INFORMAL PROOF:

Goal: When `W Γ (.op f) n = .ok (S, ae, n')`, show `ae.ctxCompat (S.applyCtx Γ)`.

Approach: Mirror the fvar (case1) proof exactly, since the op case of W is structurally identical but looks up `Γ.ops` instead of `Γ.vars`.

Steps:
1. Simplify the monadic bind in hypothesis `h` to expose the `Option.elim` on `Γ.ops.find? f`.
2. Split on whether the lookup succeeds; the failure branch is contradictory.
3. In the success branch, extract `σ` and the proof that `Γ.ops.find? f` returned `some σ`.
4. Decompose the `Except.ok.injEq` to get `S = Subst.id`, `ae = .op τ f`, `n' = n₁`.
5. Rewrite with `Subst.applyCtx_id` so the goal becomes `∃ σ, Γ.ops.find? f = some σ ∧ σ.isInstanceOf τ`.
6. Witness with `σ` from step 3, the find proof, and `Scheme.instantiate_isInstanceOf σ n`.

Key tactics likely needed: simp, split, contradiction, obtain, exact
