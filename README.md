# Computer-Assisted & Lean 4 Formalized Proof of Erich Friedman's 1998 Problem #1 ($h(n) \le 2$ for all $n \ge 22$)

> **English & 中文说明** · Self-contained C++/Python computer-assisted proof (~8.7 MB, ~4 min reproduction) **plus** complete unconditional **Lean 4.24.0** formalization (`Friedman.conjecture` & `Friedman.fullGrid`, zero `sorry`, zero custom axioms, zero unproved hypotheses).

## Problem Statement

For an integer $n \ge 1$, let $h(n)$ be the minimum possible maximum multiplicity of any square side length in an axis-aligned tiling of an $n \times n$ square by strictly smaller positive integer-sided squares.

**Theorem:** For every integer $n \ge 22$, $h(n) \le 2$.

- Original problem: Erich Friedman, [*Math Magic* — December 1998 (Integer Square Tilings)](https://erich-friedman.github.io/mathmagic/1298.html)
- Unsolved problem entry: [Erich Friedman's Unsolved Problems from Math Magic (#1)](https://erich-friedman.github.io/mathmagic/unsolved.html)

---

## Transparent AI & Verification Disclosure / 透明声明

In the spirit of scientific integrity and open-source etiquette:

1. **How This Was Built (AI-Assisted Collaboration):**
   This project began as a single-prompt experiment by `xizhicai997-code` asking **GPT-6.3 Astra** (OpenAI / Codex) to find and prove an unsolved problem posed decades ago. GPT-6.3 Astra selected Erich Friedman's Dec 1998 Problem #1, constructed the proof, built the Python/C++ verifier, and wrote the Lean 4.24.0 formalization through `fromWidthCoverage`, `throughEightMillion`, `Fast`/`Catalog`/`ReplayProof`, and all 36 `GB`/`CB` replay proofs. **Gemini 4** (Antigravity) independently audited the proof and verifiers, re-ran full verification, generated and tamper-tested all 36 C1 offline certificates (`3,594,455,040` width targets), wrote and proved `CatalogProof.lean` (`Catalog.auditSound`) and `Unconditional.lean`, compiled `VB00..VB35`, `PB00..PB35`, and `Unconditional.lean` to close the theorem unconditionally in Lean 4, and packaged this repository.
2. **Peer Review & Priority Notice:**
   This proof has **not yet undergone independent human peer review**. Public problem lists can lag behind the literature, so no claim of priority or first proof is made solely from web searches. Corrections, critiques, independent re-runs, and prior-art pointers via GitHub Issues or Pull Requests are warmly welcome!
3. **Verification Summary:**
   - ✅ **Python + C++17 Computer-Assisted Proof (`proof/`)**: 100% verified (478 small squares `22..499`, 223,971 verified perfect rectangles + alternating corner expansion + 12 prime-side gap tilings covering `22..7,999,999`; 3,323 elementary rectangles + 1,077 reserve squares; all 36 height bands covering **3,594,455,040** width targets across $[8\times 10^6,\, 2.116\times 10^9]$ with `0` uncovered widths; exact rational recursion constants).
   - ✅ **Explicit C1 Replayable Certificates (`certificates/`)**: All 36 bands (`B00`–`B35`, 3,594,455,040 targets) generated, deterministically replayed with zero PRNG/search, and negatively tamper-tested (`certificates/tests.md`, 27/27 tampered copies rejected).
   - ✅ **Unconditional Lean 4.24.0 Proof (`lean/`)**: Closed end-to-end with zero remaining hypotheses, zero `sorry`, and zero custom axioms (`lean/width/unconditional.log`):
     ```text
     Friedman.conjecture : Conjecture
     'Friedman.conjecture' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound]
     Friedman.fullGrid (n : ℕ) (hn : 22 ≤ n) : ∃ L, Valid n n AnySide L ∧ ∀ (x y : ℕ), x < n → y < n → hits L x y = 1
     'Friedman.fullGrid' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound]
     ```
     *(Trust boundary: standard Lean axioms + `Lean.ofReduceBool` / `Lean.trustCompiler` for `native_decide` computational checks; the infinite recursion via Mathlib's Bertrand postulate and unit-grid coverage `Valid.cover` use only standard axioms.)*

---

## Repository Layout

| Path | Description |
|---|---|
| [`docs/PROOF_EN.md`](docs/PROOF_EN.md) | Complete English proof writeup |
| [`docs/PROOF_ZH.md`](docs/PROOF_ZH.md) | Original Chinese proof writeup (`证明.md`) |
| [`docs/index.html`](docs/index.html) | Interactive coordinate viewer for three concrete tilings ($n = 22$, $5{,}506{,}199$, and $2{,}000{,}000{,}000$) |
| [`proof/`](proof/) | Self-contained, zero-dependency Python 3 + C++17 verification package (~8.7 MB) |
| [`certificates/`](certificates/) | C1 deterministic certificate generator (`export.cpp`), independent replay verifier (`replay.cpp`), and tamper-test report (`tests.md`) |
| [`lean/`](lean/) | Complete Lean 4.24.0 formalization (`lean/core/` + `lean/width/`, including `CatalogProof.lean`, `PB00..PB35.lean`, `Unconditional.lean`, and all logs; see [`lean/README.md`](lean/README.md)) |
| [`.github/workflows/verify.yml`](.github/workflows/verify.yml) | GitHub Actions CI running SHA-256 checks, `examples.py`, and full `verify.py` on Ubuntu |

### Minor Hardening Applied to `proof/`

During independent code audit of the original draft, two minor hygiene items were tightened in `proof/` (neither affected mathematical soundness):
- `proof/widths.cpp`: widened `(w[ord.back()] - w[ord.front()]) * 55ULL / 100ULL` to 64-bit unsigned arithmetic to eliminate silent 32-bit wraparound in Blocks 32–35.
- `proof/verify.py`: tightened `require(2 <= v <= 92 ...)` to `require(22 <= v <= 92 ...)` to match Section 3 of the proof text verbatim (all 63 keys in `blocks.json.xz` already lie in `[22, 92]`).
- Normalized all text files and `proof/SHA256.txt` to LF line endings so `sha256sum -c SHA256.txt` works cleanly on Linux, macOS, and Windows.

---

## Quick Reproduction (~4 minutes on a multi-core CPU)

Requires **Python 3.12+** and **GNU `g++`** with C++17 and OpenMP support (no third-party Python packages, no network access required).

```bash
cd proof

# 1. Verify file integrity
sha256sum -c SHA256.txt

# 2. Reconstruct & verify three concrete square tilings (22, 5506199, 2000000000)
python3 examples.py

# 3. Run the full proof verification (constants, coordinates, 22..7,999,999, and all 36 width bands)
python3 verify.py
```

For Lean 4.24.0 reproduction details, see [`lean/README.md`](lean/README.md).

---

## 中文简介

本项目给出 Erich Friedman 1998 年 12 月[未解问题清单第 1 题](https://erich-friedman.github.io/mathmagic/unsolved.html)（对所有整数 $n \ge 22$，边长为 $n$ 的正方形均可分割为更小的正整数边长正方形，且每种边长至多出现两次，即 $h(n) \le 2$）的**自包含计算机辅助证明**与**无条件 Lean 4.24.0 形式化证明**。

- **透明披露**：本项目始于 `xizhicai997-code` 向 **GPT-6.3 Astra（OpenAI / Codex）** 发出的一句 Prompt 实验；由 GPT-6.3 Astra 选题并构建证明主体、Python/C++ 核验器及绝大部分 Lean 4 形式化代码（含无穷递归、800 万以下全覆盖及 36 组 `GB`/`CB` 重放）；随后由 **Gemini 4（Antigravity）** 完成独立代码审计、全量重跑复核、36 组 C1 离线证书生成与损坏测试，并补写 `CatalogProof.lean` 与 `Unconditional.lean`、编译通过全部 `VB00..VB35`、`PB00..PB35` 与 `Unconditional.lean`，最终在 Lean 4 中无条件闭合了 `Friedman.conjecture` 与 `Friedman.fullGrid`（零 `sorry`、零自定义公理、零未证前提）。
- **审稿与先例声明**：本项目尚待数学界外部独立同行审查，不凭网络检索主张优先权，欢迎通过 Issue / PR 指正或补充先例文献！
- **完整证明稿**：中文见 [`docs/PROOF_ZH.md`](docs/PROOF_ZH.md)，英文见 [`docs/PROOF_EN.md`](docs/PROOF_EN.md)，交互坐标实例见 [`docs/index.html`](docs/index.html)，Lean 4 详细说明见 [`lean/README.md`](lean/README.md)。

---

## Acknowledgments & Credits / 致谢

- **Erich Friedman** — for posing and maintaining the [*Math Magic*](https://erich-friedman.github.io/mathmagic/1298.html) problem archive and unsolved problems list.
- **Stuart Anderson ([Squaring.net](https://www.squaring.net/sq/sr/spsr/spsr.html))** — for curating the Simple Perfect Squared Rectangles catalog (orders 9–20), from which the stripped integer sequences in `proof/rectangles.txt.xz` are derived.
- **Jonathan Sondow** — for [*Ramanujan Primes and Bertrand's Postulate*](https://arxiv.org/abs/0907.5232) ($R_4 = 29$).
- **Lean 4 & Mathlib Community** — Lean 4.24.0 and Mathlib v4.24.0 (including `Mathlib/NumberTheory/Bertrand.lean`).
- **OpenAI GPT-6.3 Astra (Codex)** & **Google DeepMind Gemini 4 (Antigravity)** — AI assistance across proof discovery, verification tooling, auditing, C1 certificate generation, and end-to-end Lean 4 formalization.

## License

Code and documentation authored in this repository are released under the [MIT License](LICENSE). Third-party mathematical catalog data (`proof/rectangles.txt.xz`) remains credited to Stuart Anderson / Squaring.net as noted in [`LICENSE`](LICENSE).
