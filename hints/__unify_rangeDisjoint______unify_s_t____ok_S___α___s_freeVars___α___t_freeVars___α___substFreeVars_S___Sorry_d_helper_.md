INFORMAL PROOF:

Goal: If `unify s t = .ok S` and `α ∉ s.freeVars` and `α ∉ t.freeVars`, then `α ∉ substFreeVars S`.

Approach: Use the `substBounded` property bundled in `ValidSubst` returned by `unifyOne`. Since `unify` calls `unifyOne (s, t) Subst.id`, the bounded property gives `substFreeVars S ⊆ s.freeVars ++ t.freeVars`, and since `α` is in neither, it's not in the range.

Steps:
1. Unfold `unify` to `(unifyOne (s, t) Subst.id).map (·.subst)`. Case-split on the result of `unifyOne`; the error case is contradictory.
2. In the `.ok r` case, `S = r.subst` and `r : ValidSubst [(s, t)] Subst.id`.
3. Extract `r.bounded : substBounded [(s, t)] r.subst Subst.id`, which unfolds to `substFreeVars r.subst ⊆ Constraints.vars [(s, t)] ++ substFreeVars Subst.id`.
4. Simplify: `Constraints.vars [(s, t)] = s.freeVars ++ t.freeVars` and `substFreeVars Subst.id = []`, so `substFreeVars S ⊆ s.freeVars ++ t.freeVars`.
5. Since `α ∉ s.freeVars` and `α ∉ t.freeVars`, we have `α ∉ s.freeVars ++ t.freeVars` (by `List.mem_append`), hence `α ∉ substFreeVars S` by the subset relation.

Key tactics likely needed: `simp [unify, Except.map]`, `split`, `simp [substBounded, Constraints.vars, Constraint.vars, substFreeVars, Subst.id, Map.values]`, `List.mem_append`, `intro hmem`, use `r.bounded hmem` to derive membership in `s.freeVars ++ t.freeVars`, then contradiction with `hs`/`ht`.
