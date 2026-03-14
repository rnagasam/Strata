# W_ctxCompat Proof Log

## Status: COMPLETE ✓
All sorry's eliminated. No axioms in Soundness.lean (only standard Lean axioms + unify_sound/unify_vars from Unify.lean).

## Key Design Decision: Decoupled `m` Parameter
- Original: `W_ctxCompat` and `W_freshFrom` used the same `n` for both the fresh counter and the bodyFresh/freshVars threshold
- Problem: In the abs/quant cases, the context is extended with `(.mono (Ty.var n))` and the counter becomes `n+1`, but `bodyFresh (n+1)` doesn't hold because `Ty.var n` has free var `n < n+1`
- Fix: Added `{m : Nat}` parameter with `(hm : m ≤ n)` to decouple the threshold from the counter
- For the abs case: use `m` (unchanged) as threshold, `n+1` as counter, `hm' : m ≤ n+1`

## Changes to Definitions/Signatures
- `instantiate_freeVars_ge`: proved (was axiom); added separate `m` and `n` parameters with `hm : m ≤ n`
- `W_freshFrom`: added `{m : Nat}` and `(hm : m ≤ n)`, conclusion uses `m` not `n`
- `noCapture_of_applyCtx`: parameter renamed from `n` to `m`
- `W_ctxCompat`: added `{m : Nat}`, `(hm : m ≤ n)`, `hfreshVarsAll`, `hfreshOpsAll`; generalizes over `m` in induction
- `W_sound_aux`: added `hfreshVarsAll`, `hfreshOpsAll`, `hbodyFresh` parameters
- `W_sound`: passes `Ctx.maxBoundVar_freshAll_vars/ops` to `W_sound_aux`

## Helper Lemmas Added
- `apply_freeVars_ge'`: generalized `apply_freeVars_ge` where only unmapped vars need ≥ m
- `mapIdx_find_some`: if `k ∈ vars`, then mapIdx substitution maps it
- `mapIdx_values_freeVars`: range of mapIdx substitution has vars ≥ n
- `freshVarsAll_applyCtx`: `List.Mem`-based freshness preserved by `applyCtx`
- `freshVarsAll_addVar_mono`: `List.Mem`-based freshness preserved by `addVar`
- `Map.mem_values_of_mem`: list membership implies values membership
- `Ctx.maxBoundVar_freshAll_vars/ops`: `List.Mem`-based freshness from `maxBoundVar`

## Proof Pattern for Compound Cases
Each compound case (app, ite, eq, quant) follows the same pattern:
1. Decompose the bind chain to extract substitutions and sub-results
2. Establish `freshFrom m` for each substitution using `W_freshFrom` and `freshFrom_unify`
3. Build `noCapture` facts using `noCapture_of_freshFrom`
4. Propagate `bodyFresh` through `applyCtx` using `bodyFresh_applyCtx`
5. Call IHs with the propagated conditions (including `freshVarsAll_applyCtx` for `List.Mem`-based freshness)
6. Rewrite the composed context using `applyCtx_compose_of_noCapture`
7. Lift `ctxCompat` through substitutions using `ctxCompat_applyAExpr` and `noCapture_of_applyCtx`
