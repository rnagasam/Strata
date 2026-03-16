# Global Instructions

## Build Commands

This project does NOT build cleanly as a whole. Never run `lake build` without arguments.

To check your work, always use:
```
lake build MyProject.ModuleName
```
Replace `MyProject.ModuleName` with the module from TARGET.md.

For example, to build Strata.Experiment.HM.Soundness, run:

```
lake build Strata.Experiment.HM.Soundness
```

## Verification

- Use `lean_diagnostic_messages(file)` as the primary check.
- If you must fall back to a shell build, use `lake build <module>` with the specific module — never bare `lake build`.

## Other Rules

- Do not modify files outside the target file unless adding a helper lemma.
