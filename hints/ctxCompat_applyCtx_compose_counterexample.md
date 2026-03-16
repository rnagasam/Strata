# Counterexample for `ctxCompat_applyCtx_compose`

## Statement (false)

```
theorem ctxCompat_applyCtx_compose (ae : AExpr) (S₂ S₁ : Subst) (Γ : Ctx)
    (h : ae.ctxCompat (S₂.applyCtx (S₁.applyCtx Γ))) :
    ae.ctxCompat ((S₂.compose S₁).applyCtx Γ)
```

## Counterexample

Concrete values:
- `σ₀ = ⟨[0], .var 1⟩` (scheme with bound var 0, body is var 1)
- `S₁ = [(1, .var 0)]`
- `S₂ = [(0, Ty.int)]`
- `Γ = { vars := [("x", σ₀)], ops := [] }`
- `ae = .fvar (.var 99) "x"`

Sequential application `S₂(S₁(Γ))` maps `"x"` to `⟨[0], .var 0⟩`.
Composed application `(S₂ ∘ S₁)(Γ)` maps `"x"` to `⟨[0], .int⟩`.

`⟨[0], .var 0⟩.isInstanceOf (.var 99)` is TRUE (witness: `[(0, .var 99)]`).
`⟨[0], .int⟩.isInstanceOf (.var 99)` is FALSE (body .int has no free vars).

So the hypothesis holds but the conclusion fails.

### Verified Lean proof (compiles)

```lean
private theorem ctxCompat_applyCtx_compose_false :
    ¬ ∀ (ae : AExpr) (S₂ S₁ : Subst) (Γ : Ctx),
      ae.ctxCompat (S₂.applyCtx (S₁.applyCtx Γ)) →
      ae.ctxCompat ((S₂.compose S₁).applyCtx Γ) := by
  intro h
  have := h (.fvar (.var 99) "x") [(0, Ty.int)] [(1, .var 0)]
    { vars := [("x", ⟨[0], .var 1⟩)], ops := [] }
    ⟨⟨[0], .var 0⟩, by native_decide, ⟨[(0, .var 99)], by native_decide⟩⟩
  simp only [AExpr.ctxCompat] at this
  obtain ⟨σ, hfind, hinst⟩ := this
  have heq : σ = ⟨[0], Ty.int⟩ := by
    have h2 : ... = some ⟨[0], Ty.int⟩ := by native_decide
    rw [h2] at hfind; exact (Option.some.inj hfind).symm
  subst heq
  exact not_isInstanceOf_int_var99 hinst
```

## Root cause

`Subst.applyScheme` filters out bound variables before applying. In sequential application, filtering happens twice (protecting bound vars). In composed application, S₂'s mapping gets folded into S₁'s via compose, bypassing the bound-variable filter.
