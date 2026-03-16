INFORMAL PROOF:

Goal: In the `ite` case of `W_ctxCompat`, show that if `W Γ (.ite c t f) n = .ok (S, ae, n')`, then `ae.ctxCompat (S.applyCtx Γ)`, where `ae` is the annotated ite expression and `S` is the accumulated substitution `S₅ ∘ S₄ ∘ S₃ ∘ S₂ ∘ S₁`.

Approach: Destructure the monadic W computation into its 5 steps (W on condition, unify with bool, W on then-branch, W on else-branch, unify then/else types). Apply the three inductive hypotheses, then lift each sub-expression's ctxCompat through the remaining substitutions using `ctxCompat_applyAExpr` and `ctxCompat_applyCtx_compose`, with freshness established via `freshness_applyCtx_vars/ops` at each level.

Steps:
1. Destructure the monadic bind into: `(S₁, aec, n₁)` from `W Γ c n`, `S₂` from unify, `(S₃, aet, n₂)` from `W ((S₂∘S₁).applyCtx Γ) t n₁`, `(S₄, aef, n')` from `W ((S₃∘S₂∘S₁).applyCtx Γ) f n₂`, `S₅` from unify.
2. Establish monotonicity: `n ≤ n₁ ≤ n₂ ≤ n'` via `W_mono`.
3. Build freshness at each context level using `freshness_applyCtx_vars/ops`:
   - `(S₂∘S₁).applyCtx Γ` fresh at `n₁` (for IH of then-branch)
   - `(S₃∘S₂∘S₁).applyCtx Γ` fresh at `n₂` (for IH of else-branch)
   - `S₃.applyCtx ((S₂∘S₁).applyCtx Γ)` fresh at `n₂` (for lifting then through S₄)
   - `S₄.applyCtx ((S₃∘S₂∘S₁).applyCtx Γ)` fresh at `n'` (for lifting else through S₅)
   - `(S₄∘S₃∘S₂∘S₁).applyCtx Γ` fresh at `n'` (for lifting through S₅)
4. Apply IHs: `ihc` gives `aec.ctxCompat (S₁.applyCtx Γ)`, `iht` gives `aet.ctxCompat (S₃.applyCtx ((S₂∘S₁).applyCtx Γ))`, `ihf` gives `aef.ctxCompat (S₄.applyCtx ((S₃∘S₂∘S₁).applyCtx Γ))`.
5. For the condition sub-expression, lift through S₂, S₃, S₄, S₅ by alternating `ctxCompat_applyAExpr` (to push through a substitution) and `ctxCompat_applyCtx_compose` (to collapse nested applyCtx into composed substitution).
6. For the then sub-expression, lift through S₄, S₅ similarly, using `compose_assoc` to rewrite `(S₄∘S₃)∘(S₂∘S₁)` into `S₄∘(S₃∘(S₂∘S₁))`.
7. For the else sub-expression, lift through S₅, using `compose_assoc` to match the target.
8. Combine the three results into the conjunction.

Key tactics likely needed: simp, split, obtain, rfl, rw [Subst.compose_assoc], exact, and the helper lemmas `AExpr.ctxCompat_applyAExpr`, `ctxCompat_applyCtx_compose`, `freshness_applyCtx_vars/ops`, `W_mono`.
