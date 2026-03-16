INFORMAL PROOF:

Goal: Fill three sorry's (c₈, t₅, f₃) in case6 (ite) of W_ctxCompat. Each lifts a
sub-expression's ctxCompat through remaining substitutions and collapses to the
final composed context (S₅∘S₄∘S₃∘S₂∘S₁).applyCtx Γ.

Approach: Replicate the case5 (app) pattern — alternate AExpr.ctxCompat_applyAExpr
(lift through one substitution) with ctxCompat_applyCtx_compose (collapse nested
applyCtx), using compose_assoc to normalize. All disjointness follows from
W_domDisjoint, W_rangeDisjoint, unify_domDisjoint, unify_rangeDisjoint, and
W_tyVarsBounded (already proved or sorry'd in the file).

Setup — disjointness facts needed (add before the sorry block):

  hW₁_dom  := W_domDisjoint hvc        -- α < n   → S₁.find? α = none
  hW₁_range := W_rangeDisjoint hvc     -- α < n   → α ∉ substFreeVars S₁
  htyBoundc := W_tyVarsBounded hvc     -- α ∈ aec.tyOf.freeVars → n ≤ α
  htyBoundt := W_tyVarsBounded hvt     -- α ∈ aet.tyOf.freeVars → n₁ ≤ α
  htyBoundf := W_tyVarsBounded hvf     -- α ∈ aef.tyOf.freeVars → n₂ ≤ α
  hW₃_dom  := W_domDisjoint hvt        -- α < n₁  → S₃.find? α = none
  hW₃_range := W_rangeDisjoint hvt     -- α < n₁  → α ∉ substFreeVars S₃
  hW₄_dom  := W_domDisjoint hvf        -- α < n₂  → S₄.find? α = none
  hW₄_range := W_rangeDisjoint hvf     -- α < n₂  → α ∉ substFreeVars S₄

  hS₂_dom α hα : S₂.find? α = none :=
    unify_domDisjoint hS₂ (absurd (htyBoundc α ·) (by omega)) (by simp [Ty.bool, Ty.freeVars])
  hS₂_range α hα : α ∉ substFreeVars S₂ :=
    unify_rangeDisjoint hS₂ (same args)

  hS₅_dom α hα : S₅.find? α = none :=
    unify_domDisjoint hS₅
      (fun hmem => by vars_apply_subset_freeVars S₄ aet.tyOf; split on ∈ tyOf vs substFreeVars;
        tyOf vars ≥ n₁ > α; substFreeVars S₄ excludes α < n₂ by hW₄_range)
      (fun hmem => absurd (htyBoundf α hmem) (by omega))
  hS₅_range α hα : α ∉ substFreeVars S₅ :=
    unify_rangeDisjoint hS₅ (same args as hS₅_dom)

Setup — freshness at n for intermediate nested contexts:

  hfV_1n   := freshness_applyCtx_vars S₁ Γ n n le_refl hfreshVars
  hfO_1n   := freshness_applyCtx_ops  S₁ Γ n n le_refl hfreshOps
  hfV_21n  := freshness_applyCtx_vars S₂ _ n n le_refl hfV_1n
  hfO_21n  := freshness_applyCtx_ops  S₂ _ n n le_refl hfO_1n
  hfV_321n := freshness_applyCtx_vars S₃ _ n n le_refl hfV_21n
  hfO_321n := freshness_applyCtx_ops  S₃ _ n n le_refl hfO_21n
  hfV_4321n := freshness_applyCtx_vars S₄ _ n n le_refl hfV_321n
  hfO_4321n := freshness_applyCtx_ops  S₄ _ n n le_refl hfO_321n

  Also need freshness at n for composed contexts (for ctxCompat_applyCtx_compose):
  hfV_c21n  := freshness_applyCtx_vars (S₂∘S₁) Γ n n le_refl hfreshVars
  hfO_c21n  := freshness_applyCtx_ops  (S₂∘S₁) Γ n n le_refl hfreshOps
  hfV_c321n := freshness_applyCtx_vars (S₃∘S₂∘S₁) Γ n n le_refl hfreshVars
  hfO_c321n := freshness_applyCtx_ops  (S₃∘S₂∘S₁) Γ n n le_refl hfreshOps

Steps for c₈ (condition — lift aec through S₂, S₃, S₄, S₅):

  1. c₁ := AExpr.ctxCompat_applyAExpr S₂ aec (S₁.applyCtx Γ) n hfV_1n hfO_1n
       (range/dom closures using hS₂_range/hS₂_dom ∘ hfV_1n/hfO_1n) ih_rc
     → (S₂ aec).ctxCompat (S₂.applyCtx (S₁.applyCtx Γ))

  2. c₂ := ctxCompat_applyCtx_compose _ S₂ S₁ Γ
       (dom/range closures using hW₁_dom/hW₁_range ∘ hfreshVars/hfreshOps) c₁
     → (S₂ aec).ctxCompat ((S₂∘S₁).applyCtx Γ)

  3. c₃ := AExpr.ctxCompat_applyAExpr S₃ (S₂ aec) ((S₂∘S₁).applyCtx Γ) n hfV_c21n hfO_c21n
       (range/dom closures: hW₃_range α (lt_of_lt_of_le (hfV_c21n ..) hle_c) etc.) c₂
     → (S₃(S₂ aec)).ctxCompat (S₃.applyCtx ((S₂∘S₁).applyCtx Γ))

  4. c₄ := ctxCompat_applyCtx_compose _ S₃ (S₂∘S₁) Γ
       (dom/range closures: need (S₂∘S₁) disjoint from Γ scheme vars;
        use W_domDisjoint of the composed subst from W_domDisjoint case6,
        or more directly: for α < n, (S₂∘S₁).find? α = none follows from
        S₁.find? α = none (hW₁_dom) and S₂.find? α = none (hS₂_dom);
        similarly for range via substFreeVars_compose) c₃
     → (S₃(S₂ aec)).ctxCompat ((S₃∘S₂∘S₁).applyCtx Γ)

  5. c₅ := AExpr.ctxCompat_applyAExpr S₄ (S₃(S₂ aec)) ((S₃∘S₂∘S₁).applyCtx Γ) n hfV_c321n hfO_c321n
       (range/dom closures: hW₄_range α (lt_of_lt_of_le .. (le_trans hle_c hle_t)) etc.) c₄
     → (S₄(S₃(S₂ aec))).ctxCompat (S₄.applyCtx ((S₃∘S₂∘S₁).applyCtx Γ))

  6. c₆ := ctxCompat_applyCtx_compose _ S₄ (S₃∘S₂∘S₁) Γ
       (dom/range of (S₃∘S₂∘S₁) on Γ scheme vars) c₅
     → (S₄(S₃(S₂ aec))).ctxCompat ((S₄∘S₃∘S₂∘S₁).applyCtx Γ)

  7. c₇ := AExpr.ctxCompat_applyAExpr S₅ (S₄(S₃(S₂ aec))) ((S₄∘S₃∘S₂∘S₁).applyCtx Γ) n
       hfV_c4321n hfO_c4321n (range/dom closures using hS₅_range/hS₅_dom) c₆
     → (S₅(S₄(S₃(S₂ aec)))).ctxCompat (S₅.applyCtx ((S₄∘S₃∘S₂∘S₁).applyCtx Γ))

  8. c₈ := ctxCompat_applyCtx_compose _ S₅ (S₄∘S₃∘S₂∘S₁) Γ
       (dom/range of (S₄∘S₃∘S₂∘S₁) on Γ scheme vars) c₇
     → (S₅(S₄(S₃(S₂ aec)))).ctxCompat ((S₅∘S₄∘S₃∘S₂∘S₁).applyCtx Γ)

  NOTE: Steps 4 and 6 need (S₂∘S₁) and (S₃∘S₂∘S₁) dom/range disjointness on Γ.
  ctxCompat_applyCtx_compose requires S_inner.find? α = none and α ∉ substFreeVars S_inner
  for scheme vars α of Γ. For composed substitutions, this follows from the individual
  disjointness facts. Alternatively, collapse in pairs: first S₂∘S₁ on Γ, then
  S₃ on (S₂∘S₁).applyCtx Γ, etc. — but ctxCompat_applyCtx_compose only collapses
  S_outer.applyCtx (S_inner.applyCtx Γ) → (S_outer∘S_inner).applyCtx Γ.

  SIMPLER ALTERNATIVE for steps 3-4: Instead of collapsing to (S₃∘S₂∘S₁).applyCtx Γ
  after each lift, keep the nested form and collapse at the end. But this requires
  more intermediate freshness facts. The case5 pattern collapses in pairs from outside.

Steps for t₅ (then-branch — lift aet through S₄, S₅):

  Starting: ih_rt : aet.ctxCompat (S₃.applyCtx ((S₂∘S₁).applyCtx Γ))

  1. t₁ := AExpr.ctxCompat_applyAExpr S₄ aet (S₃.applyCtx ((S₂∘S₁).applyCtx Γ)) n₂
       hfV_3 hfO_3 (range/dom closures using hW₄_range/hW₄_dom ∘ hfV_3/hfO_3) ih_rt
     → (S₄ aet).ctxCompat (S₄.applyCtx (S₃.applyCtx ((S₂∘S₁).applyCtx Γ)))

  2. t₂ := ctxCompat_applyCtx_compose _ S₄ S₃ ((S₂∘S₁).applyCtx Γ)
       (dom/range of S₃ on (S₂∘S₁).applyCtx Γ: hW₃_dom/hW₃_range at n₁, freshness hfV_21/hfO_21 at n₁) t₁
     → (S₄ aet).ctxCompat ((S₄∘S₃).applyCtx ((S₂∘S₁).applyCtx Γ))

  3. t₃ := ctxCompat_applyCtx_compose _ (S₄∘S₃) (S₂∘S₁) Γ
       (dom/range of (S₂∘S₁) on Γ) t₂
     → (S₄ aet).ctxCompat (((S₄∘S₃)∘(S₂∘S₁)).applyCtx Γ)
     rw [Subst.compose_assoc] → (S₄ aet).ctxCompat ((S₄∘S₃∘S₂∘S₁).applyCtx Γ)

  4. t₄ := AExpr.ctxCompat_applyAExpr S₅ (S₄ aet) ((S₄∘S₃∘S₂∘S₁).applyCtx Γ) n
       hfV_c4321n hfO_c4321n (range/dom closures using hS₅_range/hS₅_dom) t₃
     → (S₅(S₄ aet)).ctxCompat (S₅.applyCtx ((S₄∘S₃∘S₂∘S₁).applyCtx Γ))

  5. t₅ := ctxCompat_applyCtx_compose _ S₅ (S₄∘S₃∘S₂∘S₁) Γ
       (dom/range of (S₄∘S₃∘S₂∘S₁) on Γ) t₄
     → (S₅(S₄ aet)).ctxCompat ((S₅∘S₄∘S₃∘S₂∘S₁).applyCtx Γ)

  NOTE: Step 3 needs (S₂∘S₁) dom/range disjointness on Γ scheme vars.
  Step 5 needs (S₄∘S₃∘S₂∘S₁) dom/range disjointness on Γ scheme vars.
  These follow from the individual disjointness facts since all substitutions
  have dom/range disjoint from vars < n, and Γ scheme vars < n.

Steps for f₃ (else-branch — lift aef through S₅):

  Starting: ih_rf : aef.ctxCompat (S₄.applyCtx ((S₃∘S₂∘S₁).applyCtx Γ))

  1. f₁ := AExpr.ctxCompat_applyAExpr S₅ aef (S₄.applyCtx ((S₃∘S₂∘S₁).applyCtx Γ)) n
       hfV_4 hfO_4 ... wait, hfV_4 is at n', not n. Let me use freshness at n instead.
     Actually: use hfV_4n := freshness at n for S₄.applyCtx ((S₃∘S₂∘S₁).applyCtx Γ)
     = freshness_applyCtx_vars S₄ _ n n le_refl hfV_c321n
     → (S₅ aef).ctxCompat (S₅.applyCtx (S₄.applyCtx ((S₃∘S₂∘S₁).applyCtx Γ)))

  2. f₂ := ctxCompat_applyCtx_compose _ S₅ S₄ ((S₃∘S₂∘S₁).applyCtx Γ)
       (dom/range of S₄ on (S₃∘S₂∘S₁).applyCtx Γ: hW₄_dom/hW₄_range at n₂,
        freshness hfV_321/hfO_321 at n₂) f₁
     → (S₅ aef).ctxCompat ((S₅∘S₄).applyCtx ((S₃∘S₂∘S₁).applyCtx Γ))

  3. f₃ := ctxCompat_applyCtx_compose _ (S₅∘S₄) (S₃∘S₂∘S₁) Γ
       (dom/range of (S₃∘S₂∘S₁) on Γ) f₂
     → (S₅ aef).ctxCompat (((S₅∘S₄)∘(S₃∘S₂∘S₁)).applyCtx Γ)
     rw [Subst.compose_assoc] → target

CRITICAL IMPLEMENTATION NOTE:
ctxCompat_applyCtx_compose takes S_inner disjointness on Γ. When S_inner is a
composed substitution like (S₂∘S₁), we need:
  ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, (S₂∘S₁).find? α = none
  ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, α ∉ substFreeVars (S₂∘S₁)

For domain: (S₂∘S₁).find? α = none when S₁.find? α = none AND S₂.find? α = none.
This follows from Subst.compose definition and Map.find?_append'.

For range: α ∉ substFreeVars (S₂∘S₁) when α ∉ substFreeVars S₁ AND α ∉ substFreeVars S₂.
Use substFreeVars_compose (already in the file, used in W_rangeDisjoint).

Actually, looking at W_domDisjoint case6 and W_rangeDisjoint case6, the composed
substitution disjointness is already established there for the full chain. But for
ctxCompat_applyCtx_compose we need it for partial chains. The simplest approach:
prove inline that for α < n, the partial compose has find? α = none and
α ∉ substFreeVars, using the individual facts.

Key tactics likely needed:
- exact AExpr.ctxCompat_applyAExpr / ctxCompat_applyCtx_compose with closure args
- rw [Subst.compose_assoc] for normalization
- omega for arithmetic (α < n ≤ n₁ ≤ n₂)
- Nat.lt_of_lt_of_le for bridging freshness bounds
- substFreeVars_compose for range disjointness of composed substitutions
- Subst.compose / Map.find?_append' / Map.find?_fmap' for domain disjointness of composed substitutions
