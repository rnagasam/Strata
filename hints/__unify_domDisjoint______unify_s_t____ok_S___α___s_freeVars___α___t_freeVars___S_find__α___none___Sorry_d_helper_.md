INFORMAL PROOF:

Goal: If `unify s t = .ok S` and `α ∉ s.freeVars` and `α ∉ t.freeVars`, then `S.find? α = none`. That is, the output substitution of unification does not bind any variable that was absent from both input types.

Approach: Unfold `unify` into `unifyOne (s, t) Subst.id`, then prove a stronger mutual lemma about `unifyOne`/`unifyCore`: if `α` is not in the constraint's free variables and `S.find? α = none`, then the output substitution also satisfies `find? α = none`. Apply this with `Subst.id = []` where `[].find? α = none` trivially.

Steps:
1. Define the strengthened property: for `unifyOne c S` (resp. `unifyCore cs S`), if `α ∉ Constraint.vars c` (resp. `α ∉ Constraints.vars cs`) and `S.find? α = none`, then the output `.subst.find? α = none`.

2. Prove by mutual induction on `unifyOne`/`unifyCore`:

   **unifyOne cases:**
   - `(.var n, t)`: The function either returns `S` unchanged (if `S.apply (.var n) == S.apply t`) or returns `(n, S.apply t) :: S`. Since `α ∉ Constraint.vars (.var n, t) = [n] ++ t.freeVars`, we have `n ≠ α`. So `Map.find? ((n, S.apply t) :: S) α = Map.find? S α = none` (by `Map.find?` definition with `n ≠ α`).
   - `(s, .var n)`: Symmetric. Adds `(n, S.apply s)` where `n ∈ (.var n).freeVars`, so `n ≠ α`, and `find?` passes through.
   - `(.con n as, .con m bs)`: Recurses via `unifyCore (as.zip bs) S`. The constraint vars of `as.zip bs` are a subset of `Ty.varsOfList as ++ Ty.varsOfList bs = (.con n as).freeVars ++ (.con m bs).freeVars` (by `Constraints.vars_zip_subset`). Since `α` is not in the original constraint vars, it's not in the zip's vars either. Apply the IH for `unifyCore`.

   **unifyCore cases:**
   - `[]`: Returns `S` unchanged. Immediate.
   - `c :: cs`: Calls `unifyOne c S` to get `S₁`, then `unifyCore cs S₁`. Since `α ∉ Constraints.vars (c :: cs)`, we have `α ∉ Constraint.vars c` and `α ∉ Constraints.vars cs`. By IH on `unifyOne`, `S₁.find? α = none`. By IH on `unifyCore`, the final result also has `find? α = none`.

3. Apply to `unify`: `unify s t` calls `(unifyOne (s, t) Subst.id).map (·.subst)`. We have `Subst.id = []`, so `Map.find? [] α = none`. The constraint vars are `s.freeVars ++ t.freeVars`, and `α` is in neither. By the mutual lemma, the output has `find? α = none`.

Key tactics likely needed:
- Mutual induction matching the `unifyOne`/`unifyCore` recursion (possibly via `fun_induction` or a custom mutual induction principle)
- `simp [Map.find?, unify, Except.map]` to unfold definitions
- Case splits on the `if` branches in `unifyOne`
- `Constraints.vars_zip_subset` to relate zip constraint vars to con free vars
- `List.mem_append`, `Constraint.vars`, `Constraints.vars` for membership reasoning
- The key `Map.find?` fact: `Map.find? ((k, v) :: S) α = Map.find? S α` when `k ≠ α`
