# eval_StepStar Proof Log

## Status: COMPLETE ✓

`lean Problem.lean` returns exit 0 (warnings only, no errors, no sorry's, no custom axioms).

## Theorem
`Lambda.eval_StepStar`: For any expression `e` and fuel `n`, there exists `e'` such that `e →* e'` (via `StepStar`) and `e'.eraseMetadata = (eval n σ e).eraseMetadata`.

## Key Proof Structure
- By induction on `n` (fuel), then case split on `eval`'s 15+ sub-cases
- The hardest case: factory function calls (3 sub-cases: inline, concreteEval, else)
- All cases use `sm = []` (empty substitution map)

## Helper Lemmas Added
1. `mkApp_eraseMetadata` - eraseMetadata distributes over mkApp
2. `getLFuncCall_go_eraseMetadata` - getLFuncCall.go preserves eraseMetadata structure
3. `callOfLFunc_eraseMetadata_mkApp` - callOfLFunc result relates e to mkApp
4. `mkApp_StepStar_args` - stepping args inside mkApp via StepStar
5. `getLFuncCall_go_mkApp` - getLFuncCall.go on mkApp with op head reconstructs args
6. `callOfLFunc_mkApp_op` - callOfLFunc on mkApp with .op head
7. `callOfLFunc_mkApp_preserved` - callOfLFunc preserved when args change (same length)
8. `callOfLFunc_to_mkApp` - from callOfLFunc e to callOfLFunc (mkApp m op_expr args)
9. `callOfLFunc_mem_factory` - lfunc ∈ factory from callOfLFunc
10. `substFvar_eraseMetadata_both` - substFvar preserves eraseMetadata
11. `substFvar_eraseMetadata` - substFvar with default metadata preserves eraseMetadata
12. `substFvars_eraseMetadata` - substFvars preserves eraseMetadata
13. `getLFuncCall_go_app_op` - getLFuncCall.go on (app m (op ...) a)

## Changes to Existing Definitions
- Added `concreteEval_metadata_indep` field to `LFuncWF` structure

## Key Techniques
- `getLFuncCall_go_mkApp`: proved via generalized invariant - showed `go (mkApp m f args) acc = go f (args ++ acc)` when `∀ a acc', go (app m f a) acc' = go f (a :: acc')`, then instantiated for `f = op ...`
- `callOfLFunc_mkApp_preserved`: extract `.op` structure from hypothesis using `cases` on `getLFuncCall` result, then apply `callOfLFunc_mkApp_op`
- Factory function call cases: step e to mkApp with evaluated args via metadata_adjust, then use expand_fn/eval_fn on mkApp
