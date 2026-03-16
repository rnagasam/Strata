INFORMAL PROOF:

Goal: Show that the free variables of `Ty.arrow a b` equal `a.freeVars ++ b.freeVars`.

Approach: Unfold definitions and simplify.

Steps:
1. Unfold `Ty.arrow a b` to `Ty.con "→" [a, b]`.
2. Apply `Ty.vars_con` to rewrite `Ty.freeVars (.con "→" [a, b])` as `Ty.varsOfList [a, b]`.
3. Unfold `Ty.varsOfList` to `[a, b].flatMap Ty.freeVars`, which simplifies to `a.freeVars ++ b.freeVars`.

Key tactics likely needed: `simp [Ty.arrow, Ty.vars_con, Ty.varsOfList]`
