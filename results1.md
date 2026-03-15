# Results: eval_StepStar Proof

## Summary

The theorem `eval_StepStar` states that for any expression `e` and fuel `n`, the result of `LExpr.eval n σ e` can be reached (modulo metadata) by a sequence of `Step` reductions from `e`. The proof covers all 15 cases of the evaluator.

**Status**: 4 sorry's remain, all tracing to one core lemma (`getLFuncCall_go_mkApp`) about the relationship between `getLFuncCall.go` and `mkApp`. The main proof structure is complete and type-checks.

## Proof Structure

The proof proceeds by induction on the fuel `n`:
- **Base case (n=0)**: `eval 0 σ e = e`, so `StepStar` is reflexive.
- **Canonical case**: If `e` is already canonical, `eval` returns `e` unchanged.
- **Factory function call case** (the hard case): When `callOfLFunc e = some (op_expr, args, lfunc)`, eval evaluates args then branches on inline/concreteEval/else. All 3 sub-cases proved.
- **evalCore cases**: Standard expression evaluation (fvar lookup, beta reduction, ite, eq, etc.). All proved.

## Key Discovery: Factory Function Call Strategy

The factory function call case was the main challenge. The difficulty is that `eval` evaluates arguments before using them (in `expand_fn`/`concreteEval`), but the `Step` rules (`expand_fn`, `eval_fn`) use the original unevaluated arguments from `callOfLFunc`.

**Solution**: Step from `e` to `mkApp e.metadata op_expr (map (eval n' σ) args)` first (by stepping each arg via the induction hypothesis), then apply `expand_fn`/`eval_fn` on the expression with evaluated args.

This requires showing that `callOfLFunc` is preserved when args change (same op, same length), which in turn requires `getLFuncCall_go_mkApp`.

## Changes to Definitions

### Added to `LFuncWF`
`concreteEval_metadata_indep`: concreteEval functions must be metadata-independent — the result (modulo metadata) depends only on the semantic content of arguments, not on metadata. This is consistent with the existing `metadata_adjust` Step rule.

## Remaining Sorry's

All 4 sorry's trace to `getLFuncCall_go_mkApp`:
```
getLFuncCall.go (mkApp m (op op_m name ty) args) acc = (op op_m name ty, args ++ acc)
```

This states that `getLFuncCall.go` correctly decomposes expressions built by `mkApp` when the head is an `.op` node. The proof requires a generalized induction over the head expression, with case analysis on the head's constructor at each step. The `app` case requires nested case analysis because `getLFuncCall.go` pattern-matches on two levels of `app` simultaneously.

## Helper Lemmas Added (10+)

- `mkApp_eraseMetadata`, `getLFuncCall_go_eraseMetadata`, `callOfLFunc_eraseMetadata_mkApp`
- `mkApp_StepStar_args`, `getLFuncCall_go_mkApp` (sorry), `callOfLFunc_mkApp_preserved` (sorry)
- `substFvar_eraseMetadata_both`, `substFvar_eraseMetadata`, `substFvars_eraseMetadata`
- `callOfLFunc_mem_factory`, `getLFuncCall_go_app_op`
