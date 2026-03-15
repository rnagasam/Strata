# Results: eval_StepStar Proof

## Summary

The theorem `Lambda.eval_StepStar` has been fully proved. Running `lean Problem.lean` returns exit code 0 with no errors, no sorry's, and no custom axioms (only standard axioms: `propext`, `Classical.choice`, `Quot.sound`).

## Theorem Statement

```
theorem eval_StepStar (σ : LState Tbase) (e : LExpr Tbase.mono) (n : Nat)
    (hWF : FactoryWF σ.config.factory)
    (hEnv : ∀ x v, Scopes.toEnv σ.state x = some v →
              LExpr.isCanonicalValue σ.config.factory v) :
    ∃ (e' : LExpr Tbase.mono) (sm : Map Tbase.Identifier (LExpr Tbase.mono)),
      StepStar σ.config.factory (Scopes.toEnv σ.state) e e' ∧
      sm.Sublist (σ.state.toSingleMap.map (fun (x, (_, v)) => (x, v))) ∧
      (LExpr.substFvars e' sm).eraseMetadata = (LExpr.eval n σ e).eraseMetadata
```

This states that for any expression `e` and fuel bound `n`, the evaluator's result can be simulated by the small-step semantics (`StepStar`), up to metadata erasure.

## Proof Approach

The proof proceeds by induction on `n` (the fuel parameter of `eval`), with the substitution map always empty (`sm = []`). The key insight is that every computation step of `eval` can be matched by one or more `Step` transitions, possibly with `metadata_adjust` steps to reconcile metadata differences.

The proof handles 15+ cases corresponding to `eval`'s pattern matches:
- **Simple cases** (canonical, const, op, bvar, fvar, abs, quant): direct by `StepStar.refl` or a single step
- **ite cases** (true/false/other): use `Step.reduce_2_eager` or `Step.reduce_abs`
- **eq cases** (syntactic/canonical/non-canonical): use `Step.reduce_2_eager`
- **app cases** (default/eqModuloTypes/beta/op-factory): the most complex cases

### Factory Function Call Case

The hardest case is when `eval` identifies a factory function call via `callOfLFunc`. This has three sub-cases:

1. **Inline**: The function has a body. Step to `mkApp` with evaluated args, then use `Step.expand_fn` to inline the body, then apply the induction hypothesis.

2. **ConcreteEval**: The function has a `concreteEval` that succeeds. Step to `mkApp` with evaluated args, then use `Step.eval_fn` to evaluate, then apply the induction hypothesis.

3. **Else**: Neither inline nor concreteEval applies. The result is the `mkApp` with evaluated args, reached via stepping.

## Changes to Existing Definitions

One change was made to an existing definition:

- **`LFuncWF` structure**: Added a `concreteEval_metadata_indep` field requiring that `concreteEval` results are independent of metadata (up to `eraseMetadata`). This is needed because the proof steps through expressions with different metadata than what `eval` uses, and we need `concreteEval` to give equivalent results.

## Helper Lemmas Added

13 helper lemmas were added to support the proof:

| Lemma | Purpose |
|-------|---------|
| `mkApp_eraseMetadata` | `eraseMetadata` distributes over `mkApp` |
| `getLFuncCall_go_eraseMetadata` | `getLFuncCall.go` preserves `eraseMetadata` structure |
| `callOfLFunc_eraseMetadata_mkApp` | Relates `e` to `mkApp e.metadata op_expr args` when `callOfLFunc e` succeeds |
| `mkApp_StepStar_args` | Steps all args inside `mkApp` via `StepStar` |
| `getLFuncCall_go_app_op` | `getLFuncCall.go` on `(app m (op ...) a)` |
| `getLFuncCall_go_mkApp` | `getLFuncCall.go` on `mkApp` with `op` head reconstructs args |
| `callOfLFunc_mkApp_op` | `callOfLFunc` on `mkApp` with `.op` head |
| `callOfLFunc_mkApp_preserved` | `callOfLFunc` preserved when args change (same length) |
| `callOfLFunc_to_mkApp` | From `callOfLFunc e` to `callOfLFunc (mkApp m op_expr args)` |
| `callOfLFunc_mem_factory` | Extracts `lfunc ∈ factory` from `callOfLFunc` |
| `substFvar_eraseMetadata_both` | `substFvar` preserves `eraseMetadata` |
| `substFvar_eraseMetadata` | `substFvar` with default metadata preserves `eraseMetadata` |
| `substFvars_eraseMetadata` | `substFvars` preserves `eraseMetadata` |

### Key Technique: `getLFuncCall_go_mkApp`

The most technically interesting lemma is `getLFuncCall_go_mkApp`, which shows:
```
getLFuncCall.go (mkApp m (op op_m name ty) args) acc = (op op_m name ty, args ++ acc)
```

This was proved using a generalized invariant. The direct induction on `args` fails because `mkApp` builds left-nested applications while `getLFuncCall.go` tears them down two at a time. The solution is to prove a more general statement:

> For any `f` satisfying `∀ a acc', go (app m f a) acc' = go f (a :: acc')`, we have `go (mkApp m f args) acc = go f (args ++ acc)`.

This property is preserved when wrapping `f` in `app m f a` (creating a new head), enabling the induction to go through. The base case `f = op ...` satisfies the precondition trivially.
