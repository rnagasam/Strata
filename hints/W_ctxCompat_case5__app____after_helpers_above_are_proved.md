INFORMAL PROOF:

Goal: Prove that the app case of W produces an annotated expression that is context-compatible. Specifically, if W Γ e₁ n = (S₁, ae₁, n₁) and W (S₁.applyCtx Γ) e₂ n₁ = (S₂, ae₂, n₂) and unify succeeds with S₃, then `.app fnTy argTy (S₃.applyAExpr (S₂.applyAExpr ae₁)) (S₃.applyAExpr ae₂)` is ctxCompat with `(S₃.compose (S₂.compose S₁)).applyCtx Γ`.

Approach: Destructure the monadic computation, apply inductive hypotheses for both sub-expressions, then lift ctxCompat through successive substitutions using `AExpr.ctxCompat_applyAExpr` and compose contexts using `ctxCompat_applyCtx_compose` and `Subst.compose_assoc`.

Steps:
1. Destructure h using simp/split/contradiction to extract (S₁, ae₁, n₁), (S₂, ae₂, n₂), S₃.
2. Establish monotonicity: n ≤ n₁ (from W_mono on first call), n₁ ≤ n₂ (from W_mono on second call).
3. Establish freshness at intermediate levels using freshness_applyCtx_vars/ops:
   - S₁.applyCtx Γ is fresh at n₁
   - S₂.applyCtx (S₁.applyCtx Γ) is fresh at n₂
4. Apply ih₁ to get ae₁.ctxCompat (S₁.applyCtx Γ).
5. Apply ih₂ (with freshness at n₁ for S₁.applyCtx Γ) to get ae₂.ctxCompat (S₂.applyCtx (S₁.applyCtx Γ)).
6. For the function part: lift ae₁ through S₂ then S₃ using ctxCompat_applyAExpr twice, then compose contexts twice with ctxCompat_applyCtx_compose, and rewrite with compose_assoc.
7. For the argument part: lift ae₂ through S₃ using ctxCompat_applyAExpr once, then compose contexts twice with ctxCompat_applyCtx_compose, and rewrite with compose_assoc.
8. Combine both parts into the conjunction.

Key tactics likely needed: simp, split, obtain, exact, rw [Subst.compose_assoc]

DONE: W_ctxCompat/case5
