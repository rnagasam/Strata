INFORMAL PROOF:

Goal: Show that `(S.applyScheme σ).vars = σ.vars` for any substitution `S` and scheme `σ`.

Approach: Definitional equality (rfl).

Steps:
1. `Subst.applyScheme` is defined as `⟨σ.vars, S'.apply σ.body⟩` where `S'` is `S` filtered by `σ.vars`.
2. The `.vars` projection of `⟨σ.vars, _⟩` is `σ.vars` by definition.
3. Therefore the goal holds by `rfl`.

Key tactics likely needed: `rfl`
