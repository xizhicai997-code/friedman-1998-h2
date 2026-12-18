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

- **Zero remaining hypotheses** (the previously open `WidthCoverage` hypothesis in `lean/core/WidthGoal.lean` is completely discharged by `allBands` in [`width/Unconditional.lean`](width/Unconditional.lean)).
- **Zero `sorry`, zero `admit`, zero custom `axiom`, zero `unsafe` / `@[implemented_by]` / `@[extern]`** across the entire codebase.
- **Trust boundary**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) plus `Lean.ofReduceBool` and `Lean.trustCompiler` for `native_decide` computational checks (finite coordinates `22..7,999,999`, elementary/reserve tables, and the 36 width-band strip catalogs and C1 certificate replays). The infinite recursive reduction (`Main.lean` / `Reduction.lean`, using Mathlib's Bertrand postulate rather than postulating Ramanujan primes) and the unit-grid coverage theorem (`Grid.lean` / `Valid.cover`) use only standard axioms.
- **Independent review status**: Pending independent external human peer review and formal prior-art survey.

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

## Full From-Scratch Reproduction (Fresh Checkout)

To keep `git clone` fast and lightweight (~10 MB total), the machine-generated bulk certificate literal files (~476 MB uncompressed across `Part00..Part79.lean` and `GB/CB/VB00..35.lean`) are not stored as raw blobs in Git history. All human-written proof modules, all 36 per-band theorem files `PB00..PB35.lean`, all compilation logs, and **all deterministic regeneration scripts** are included in this repository.

Use **Lean 4.24.0** (matching `lean/core/lean-toolchain`), matching **Mathlib v4.24.0**, **Python 3.12+**, and **GNU `g++`** (C++17). Always test from a fresh checkout to avoid reusing stale generated files. The computational declarations rely on Lean's native compiler (`native_decide`).

### Windows PowerShell

Run from the repository root with `lean`, `leanc`, `lake`, `python`, and `g++` on `PATH` (stop on any nonzero `$LASTEXITCODE`):

```powershell
python certificates/run.py --all
python certificates/run.py --all --verify

Set-Location lean/core
lake update
# Note: if mathlib's optional post-update ProofWidgets hook fails, proceed directly to the next line:
lake exe cache get Mathlib.NumberTheory.Bertrand
python seedgen.py
python make_cases.py
lake env python recheck.py

$core = (Get-Location).Path
$env:LEAN_PATH = (lake env python -c "import os;print(os.environ['LEAN_PATH'])")
Set-Location ../width
$env:LEAN_PATH = (Get-Location).Path + ";" + $core + ";" + $env:LEAN_PATH

lean -o Fast.olean -c Fast.c Fast.lean
leanc -O3 -shared -o Fast.dll Fast.c
lean -o Catalog.olean -c Catalog.c Catalog.lean
leanc -O3 -shared -o Catalog.dll Catalog.c Fast.dll

python prepare.py (0..35)
python recipes.py
lean -o Meta.olean Meta.lean
lean -o ReplayProof.olean ReplayProof.lean
lean -o CatalogProof.olean CatalogProof.lean
python replay_all.py
python build_all_vp.py
```

### Linux / macOS (Bash)

Run from the repository root with `lean`, `leanc`, `lake`, `python3`, and `g++` on `PATH`:

```bash
set -euo pipefail
python3 certificates/run.py --all
python3 certificates/run.py --all --verify

cd lean/core
lake update
# Note: if mathlib's optional post-update ProofWidgets hook fails, proceed directly to the next line:
lake exe cache get Mathlib.NumberTheory.Bertrand
python3 seedgen.py
python3 make_cases.py
lake env python3 recheck.py

CORE="$(pwd)"
MATHLIB_LEAN_PATH="$(lake env python3 -c 'import os; print(os.environ["LEAN_PATH"])')"
cd ../width
export LEAN_PATH="$(pwd):${CORE}:${MATHLIB_LEAN_PATH}"

if [[ "$(uname -s)" == "Darwin" ]]; then
  EXT=dylib
  FAST_LINK="-Wl,-install_name,@rpath/Fast.dylib"
  CAT_LINK="./Fast.dylib -Wl,-rpath,@loader_path"
else
  EXT=so
  FAST_LINK="-Wl,-soname,Fast.so"
  CAT_LINK="-L. -l:Fast.so -Wl,-rpath,\$ORIGIN"
fi

lean -o Fast.olean -c Fast.c Fast.lean
# Export initialize_Fast and initialize_Catalog for Lean's plugin loader.
leanc -O3 -shared -fPIC -DLEAN_EXPORTING ${FAST_LINK} -o "Fast.${EXT}" Fast.c
lean -o Catalog.olean -c Catalog.c Catalog.lean
leanc -O3 -shared -fPIC -DLEAN_EXPORTING -o "Catalog.${EXT}" Catalog.c ${CAT_LINK}

python3 prepare.py {0..35}
python3 recipes.py
lean -o Meta.olean Meta.lean
lean -o ReplayProof.olean ReplayProof.lean
lean -o CatalogProof.olean CatalogProof.lean
python3 replay_all.py
python3 build_all_vp.py
```

*(Set `LEAN_WORKERS` for `recheck.py` and `JOBS` for `replay_all.py` / `build_all_vp.py` to tune CPU parallelism.)*
