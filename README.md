# Computer-Assisted Proof of Erich Friedman's 1998 Problem #1 ($h(n) \le 2$ for all $n \ge 22$)

> **English & 中文说明** · Self-contained, machine-verifiable computer-assisted proof (Python + C++17) + Lean 4 formalization in progress.

## Problem Statement

For an integer $n \ge 1$, let $h(n)$ be the minimum possible maximum multiplicity of any square side length in a tiling of an $n \times n$ square by strictly smaller positive integer-sided squares.

**Proposition:** For every integer $n \ge 22$, $h(n) \le 2$.

- Original problem: Erich Friedman, [*Math Magic* — December 1998 (Integer Square Tilings)](https://erich-friedman.github.io/mathmagic/1298.html)
- Unsolved problem entry: [Erich Friedman's Unsolved Problems from Math Magic (#1)](https://erich-friedman.github.io/mathmagic/unsolved.html)

---

## Transparent AI & Verification Disclosure / 透明声明

In the spirit of scientific integrity and open-source etiquette, please note:

1. **AI-Assisted Construction:** This proof, its verification scripts, finite certificates, and accompanying Lean 4 formalization were generated through an AI experiment initiated by `xizhicai997-code` with **GPT-6.3 Astra** (OpenAI / Codex), followed by independent code audit, full local re-verification, certificate generation, and repository packaging assisted by **Gemini 4** (Antigravity).
2. **Review & Priority Status:** This repository has **not yet undergone independent human peer review**. Public problem lists can lag behind the literature, so no claim of priority or first proof is made solely from web searches. Corrections, critiques, and prior-art pointers via GitHub Issues or Pull Requests are warmly welcome!
3. **Current Verification Scope:**
   - ✅ **Python + C++17 Computer-Assisted Proof (`proof/`)**: **100% complete and verified** (478 small squares `22..499`, 223,971 verified perfect rectangles + alternating corner expansion + 12 prime-side gap tilings covering `22..7,999,999`; 3,323 elementary rectangles + 1,077 reserve squares; all 36 height bands covering **3,594,455,040** width targets across $[8\times 10^6,\, 2.116\times 10^9]$ with `0` uncovered widths; exact rational recursion constants).
   - ✅ **Explicit C1 Replayable Certificates (`FriedmanAG`)**: All 36 height bands (`B00`–`B35`, 3,594,455,040 width targets) independently exported, replayed with zero search/PRNG, and negatively tamper-tested.
   - 🔄 **Lean 4.24 Formalization (`lean/`)**: Core geometric tiling theorem (`Valid.cover`), infinite recursive reduction using Mathlib's Bertrand postulate (`fromFinite`, standard axioms only), all small squares $22 \le n \le 8\,000\,000$ (`throughEightMillion`), and strip reduction (`fromWidthCoverage : WidthCoverage → Conjecture`) are already compiled in Lean 4 with zero `sorry`. Full Lean closure of the final `WidthCoverage` hypothesis is actively in progress and will be pushed once verified.

---

## Repository Layout

| Path | Description |
|---|---|
| [`docs/PROOF_EN.md`](docs/PROOF_EN.md) | Complete English proof writeup |
| [`docs/PROOF_ZH.md`](docs/PROOF_ZH.md) | Original Chinese proof writeup (`证明.md`) |
| [`docs/index.html`](docs/index.html) | Interactive coordinate viewer for three concrete tilings ($n = 22$, $5{,}506{,}199$, and $2{,}000{,}000{,}000$) |
| [`proof/`](proof/) | Self-contained, zero-dependency Python 3 + C++17 verification package (~8.7 MB) |
| [`.github/workflows/verify.yml`](.github/workflows/verify.yml) | GitHub Actions CI running SHA-256 checks, `examples.py`, and full `verify.py` on Ubuntu |

### Minor Hardening Applied to the Published Verifier Copy

During independent code audit of the original draft, two minor hygiene items were tightened in `proof/` (neither affected mathematical soundness of the original run):

- `proof/widths.cpp`: widened `(w[ord.back()] - w[ord.front()]) * 55ULL / 100ULL` to 64-bit unsigned arithmetic to avoid silent 32-bit wraparound in Blocks 32–35 (where the wrapped quotient still happened to exceed `480000`).
- `proof/verify.py`: tightened `require(2 <= v <= 92 ...)` to `require(22 <= v <= 92 ...)` so the code matches Section 3 of the proof text verbatim (all 63 keys in `blocks.json.xz` already lie in `[22, 92]`).
- Normalized all text files and `proof/SHA256.txt` to LF line endings so `sha256sum -c SHA256.txt` works cleanly across Linux, macOS, and Windows.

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

Or run the two halves separately:

```bash
python3 verify.py --small-only
python3 verify.py --bands-only
```

---

## 中文简介

本项目给出 Erich Friedman 1998 年 12 月[未解问题清单第 1 题](https://erich-friedman.github.io/mathmagic/unsolved.html)（对所有整数 $n \ge 22$，边长为 $n$ 的正方形均可分割为更小的正整数边长正方形，且每种边长至多出现两次，即 $h(n) \le 2$）的**自包含计算机辅助证明**与复核程序。

- **透明披露**：本证明由 `xizhicai997-code` 发起单句 Prompt 实验，借助 **GPT-6.3 Astra** 构造思路、程序与证书，并由 **Gemini 4** 协助完成独立代码审计、全量复现、36 组 C1 离线证书生成与仓库整理。目前尚待数学界外部独立同行审查，不凭检索主张优先权，欢迎通过 Issue / PR 指正或补充文献先例！
- **完整中文证明稿**：见 [`docs/PROOF_ZH.md`](docs/PROOF_ZH.md)（英文译本见 [`docs/PROOF_EN.md`](docs/PROOF_EN.md)）。
- **在线交互实例**：[`docs/index.html`](docs/index.html) 展示了 $n = 22$、$5{,}506{,}199$ 和 $2{,}000{,}000{,}000$ 三个完整坐标分割实例。
- **复现方法**：进入 `proof/` 目录后执行 `python verify.py` 与 `python examples.py` 即可零依赖全量复跑（约 4 分钟）。Lean 4 形式化部分正在收尾 `WidthCoverage`，完成后将同步提交至本仓库。

---

## Acknowledgments & Credits / 致谢

- **Erich Friedman** — for posing and maintaining the [*Math Magic*](https://erich-friedman.github.io/mathmagic/1298.html) problem archive and unsolved problems list.
- **Stuart Anderson ([Squaring.net](https://www.squaring.net/sq/sr/spsr/spsr.html))** — for curating the Simple Perfect Squared Rectangles catalog (orders 9–20), from which the stripped integer sequences in `proof/rectangles.txt.xz` are derived.
- **Jonathan Sondow** — for [*Ramanujan Primes and Bertrand's Postulate*](https://arxiv.org/abs/0907.5232) ($R_4 = 29$).
- **OpenAI GPT-6.3 Astra (Codex)** & **Google DeepMind Gemini 4 (Antigravity)** — AI assistance for proof construction, verification tooling, auditing, and Lean 4 formalization.

## License

Code and documentation authored in this repository are released under the [MIT License](LICENSE). Third-party mathematical catalog data (`proof/rectangles.txt.xz`) remains credited to Stuart Anderson / Squaring.net as noted in [`LICENSE`](LICENSE).
