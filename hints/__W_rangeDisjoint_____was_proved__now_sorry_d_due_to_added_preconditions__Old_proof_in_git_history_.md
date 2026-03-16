INFORMAL PROOF:

Goal: If W Γ e n = .ok (S, ae, n') with the standard freshness preconditions on Γ and n, then for every α < n, α does not appear in the free variables of the range of S (i.e., α ∉ substFreeVars S).

Approach: Direct corollary of the private helper `W_domRangeDisjoint`, which proves both domain and range disjointness simultaneously by structural induction on W. We simply project the second component (.2) of the conjunction.

Steps:
1. Introduce α and the hypothesis hα : α < n.
2. Derive α ∉ Scheme.freeVarsCtx Γ from hα and hctxFreeVars (since hctxFreeVars says free vars of Γ are ≥ n, but α < n).
3. Apply W_domRangeDisjoint with hfreshVars, hfreshOps, h, hα, and the derived context-freshness fact.
4. Project .2 from the resulting conjunction (S.find? α = none ∧ α ∉ substFreeVars S).

Key tactics likely needed: intro, exact, .2 projection, Nat.not_le.mpr

Note: The theorem had to be moved after W_domRangeDisjoint in the file since that helper is private and must be in scope.
