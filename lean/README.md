# Lean 4.24.0 Unconditional Formalization (`Friedman.conjecture`)

This directory contains the complete **Lean 4.24.0 + Mathlib v4.24.0** formalization of Erich Friedman's December 1998 Problem #1:

```lean
def Friedman.Conjecture : Prop := ∀ n : Nat, 22 ≤ n → Square n

theorem Friedman.conjecture : Conjecture
theorem Friedman.fullGrid (n : Nat) (hn : 22 ≤ n) :
    ∃ L, Valid n n AnySide L ∧ ∀ x y, x < n → y < n → hits L x y = 1
```

## Verified Output (`lean/width/unconditional.log`)

```text
Friedman.conjecture : Conjecture
'Friedman.conjecture' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound]
Friedman.fullGrid (n : ℕ) (hn : 22 ≤ n) : ∃ L, Valid n n AnySide L ∧ ∀ (x y : ℕ), x < n → y < n → hits L x y = 1
'Friedman.fullGrid' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound]
```

- **Zero remaining hypotheses** (previously open `WidthCoverage` is completely closed by `allBands` in `lean/width/Unconditional.lean`).
- **Zero `sorry`, zero `admit`, zero custom `axiom`, zero `unsafe` / `@[implemented_by]` / `@[extern]`** across the entire codebase.
- **Trust boundary**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) plus `Lean.ofReduceBool` and `Lean.trustCompiler` for `native_decide` computational checks (finite coordinates `22..7,999,999`, elementary/reserve tables, and the 36 width-band strip catalogs and C1 certificate replays). The infinite recursive reduction (`Main.lean` / `Reduction.lean`, using Mathlib's Bertrand postulate rather than postulating Ramanujan primes) and the unit-grid coverage theorem (`Grid.lean` / `Valid.cover`) use only standard axioms.

## Architecture

### `lean/core/` (Geometry, Infinite Reduction, Small Range `22..8,000,000`, Strip Theory)

| Module | Role |
|---|---|
| `Geometry.lean`, `Grid.lean` | Axis-aligned integer square tiling (`Valid`, `Fits`, `Apart`, `area`, `freq <= 2`) and unit-cell single-coverage theorem (`Valid.cover`) |
| `Split.lean`, `Balance.lean`, `Labels.lean`, `Tail.lean`, `Main.lean`, `Reduction.lean` | Exact integer-inequality aspect-ratio preservation + Mathlib Bertrand-postulate prime supply + inductive recursion proving `fromFinite : Small → Rectangles → Conjecture` |
| `Checker.lean`, `Examples.lean`, `ExtraData.lean`, `Blocks.lean`, `Small.lean`, `Batch.lean`, `CheckedSmall.lean` | Verified tilings for `22..499`, 12 prime gaps, 3,323 elementary rectangles, 1,077 reserve squares, and `allSmall` / `throughEightMillion` (`22 ≤ n ≤ 8,000,000`) via 80 compiled batches `Part00..Part79` |
| `Strips.lean`, `Rows.lean`, `ArithmeticBands.lean`, `WidthGoal.lean`, `Instances.lean`, `Family.lean`, `Result.lean` | Soundness of coprime strip assembly (`stripSound`, `widthSound`, `widthsToRectangles`, `fromWidthCoverage : WidthCoverage → Conjecture`) |

### `lean/width/` (Closing `WidthCoverage` Across All 36 Bands — 3,594,455,040 Width Targets)

| Module | Role |
|---|---|
| `Fast.lean`, `ReplayProof.lean` | Compact C1 prefix/tail replay checker and soundness theorem `Fast.replaySound : CertifiedGraph lo hi (graph gs) → replay ... = true → BandOK lo hi` |
| `Catalog.lean`, `Meta.lean`, `CatalogProof.lean` | Arithmetic strip-catalog & conflict-graph checker and soundness theorem `Catalog.auditSound : audit ... = true → CertifiedGraph lo hi (graph gs)` |
| `PB00.lean`–`PB35.lean` | Per-band theorems `B00.band` through `B35.band : Fast.BandOK lo hi`, combining `Catalog.auditSound` (from `VB00..VB35`) and `Fast.replaySound` (from `CB00..CB35`) |
| `Unconditional.lean` | Assembles `B00.band`–`B35.band` into `allBands : WidthCoverage` and closes `Friedman.conjecture : Conjecture` and `Friedman.fullGrid` |

## Why Bulk Generated Data Files Are Kept Out of Git History

To keep `git clone` fast and lightweight (~10 MB total), the machine-generated bulk certificate literal files (~476 MB uncompressed across `Part00..Part79.lean` and `GB/CB/VB00..35.lean`) are not stored directly as raw text blobs in Git history. All human-written proof modules, all 36 per-band theorem files `PB00..PB35.lean`, all compilation logs (`unconditional.log`, `verify_bands.log`, `replay.log`, `result.log`, `audit.log`, `checkedSmall.log`, `parts.log`), and **all deterministic regeneration scripts** are included in this repository:

1. **From scratch (fully self-contained from `proof/`):**
   - Generate the 36 C1 certificates in `certificates/` (`python run.py --all && python run.py --all --verify`, ~7 min, using `proof/bands.json.xz`, `proof/blocks.json.xz`, `proof/widths.cpp`).
   - Generate `Part00..Part79.lean` in `lean/core/` using the included generators (`seedgen.py` / `make_cases.py` / `data.py`) and run `python recheck.py`.
   - Generate `GB/CB/VB00..35.lean` in `lean/width/` via `prepare.py` + `recipes.py`, compile `Fast`/`Catalog` plugins, run `replay_all.py` and `build_all_vp.py` to produce `Unconditional.olean`.
2. **Pre-generated bulk certificate archives:** Look for optional compressed archives in the repository's **GitHub Releases** (when attached).
