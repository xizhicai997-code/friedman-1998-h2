# Tiling Squares with Each Side Length Appearing at Most Twice

**Computer-Assisted Proof Draft · December 17, 2026 · Pending Independent External Review**

*(English translation of [PROOF_ZH.md](PROOF_ZH.md). An unconditional **Lean 4.24.0** formalization of the full proposition—with zero remaining hypotheses, zero `sorry`, and zero custom axioms, using `native_decide` for finite computations—was subsequently completed on December 18, 2026 in [`../lean/`](../lean/README.md). Independent external peer review and prior-art confirmation remain pending.)*

**Proposition.** For every integer $n \ge 22$, an $n \times n$ square can be tiled by integer-sided squares strictly smaller than $n$ such that every square side length appears at most twice.

This problem originates from Erich Friedman's [December 1998 Math Magic problem](https://erich-friedman.github.io/mathmagic/1298.html), and the universal statement with threshold $22$ appears as [Unsolved Problem #1](https://erich-friedman.github.io/mathmagic/unsolved.html). Here we prove the upper bound $h(n) \le 2$ (without requiring every size to appear twice, and without deciding which $n$ admit $h(n) = 1$). All tilings use axis-aligned integer squares.

---

## 1. Why Finite Computation Solves the Infinite Problem

Call a tiling of an integer rectangle *valid* if it tiles the rectangle exactly using positive integer squares with each side length appearing at most twice. Uniform integer scaling preserves validity. A sufficient condition for combining disjoint valid tilings is that their sets of square side lengths are pairwise disjoint.

We first prove a recursive reduction that splits any sufficiently large square into four smaller rectangles and recurses. Each recursion level assigns four distinct primes as scaling factors to its four children. Leaf tilings contain none of the primes used at any recursion level, ensuring that sibling subtrees never share a square size.

It suffices to establish two finite statements (verified in Sections 3–6):

- **Statement S.** Every integer $n$ with $22 \le n < 8\,000\,000$ admits a valid tiling of the $n \times n$ square using strictly smaller squares.
- **Statement R.** Every integer rectangle with short side $X$ and long side $Y$ satisfying $8\,000\,000 \le Y \le 2\,116\,000\,000$ and $20Y/23 \le X \le Y$ admits a valid tiling in which every square side length is a product of positive integers $\le 92$ and one positive integer $< 12\,416$ coprime to all 28 primes listed in Section 2. Moreover, when $X = Y$, every tile is strictly smaller than $Y$.

---

## 2. Recursive Step and Termination

Let $T_j = 1\,840\,000\,000 \cdot 150^j$. Starting from a square of side $\ge T_0$, while the current rectangle's short side $m$ satisfies $m \ge T_0$, let $j \ge 0$ be the unique index with $T_j \le m < T_{j+1}$, and choose four primes $(p, q, r, s)$ as follows:

| $j$ | $p$ | $q$ | $r$ | $s$ |
|---:|---:|---:|---:|---:|
| 0 | 97 | 101 | 103 | 107 |
| 1 | 197 | 199 | 211 | 223 |
| 2 | 401 | 409 | 419 | 421 |
| 3 | 809 | 811 | 821 | 823 |
| 4 | 1601 | 1607 | 1609 | 1613 |
| 5 | 3203 | 3209 | 3217 | 3221 |
| 6 | 6421 | 6427 | 6449 | 6451 |

For $j \ge 7$, pick the four smallest primes in $(97 \cdot 2^j, 194 \cdot 2^j]$. Since $194 \cdot 2^7 = 24\,832 \ge 29 = R_4$ (the fourth Ramanujan prime; see [Sondow, *Ramanujan Primes and Bertrand's Postulate*](https://arxiv.org/abs/0907.5232)), at least four primes exist in each such interval. These intervals are pairwise disjoint and strictly above all 28 primes in the table ($\max = 6451 < 12\,416 = 97 \cdot 2^7$).

Let the current rectangle have dimensions $A \times B$, and set $D = pqrs$. Cut it with one vertical and one horizontal line into four sub-rectangles satisfying:

$$
A = A_1 + A_2,\quad pq \mid A_1,\quad rs \mid A_2,
\qquad
B = B_1 + B_2,\quad pr \mid B_1,\quad qs \mid B_2.
$$

By the Chinese Remainder Theorem, $A_1$ belongs to a unique residue class mod $D$; pick the representative closest to $A/2$ (and similarly for $B_1$). Each cut lies within $D/2$ of the midpoint. Scale down the four child rectangles by their respective primes, recurse, and scale back up:

| | Width $A_1$ | Width $A_2$ |
|---|---:|---:|
| **Height $B_1$** | $p$ | $r$ |
| **Height $B_2$** | $q$ | $s$ |

**Distortion bound.** Set $e_j = D / T_j$. For $j \ge 7$, $e_j \le 194^4 (16/150)^j / T_0$. Summing the first seven exact terms and the geometric tail (verified in exact rational arithmetic by `verify.py`) yields:

$$
\sum_{j \ge 0} e_j \le \sum_{j=0}^{6} \frac{D_j}{T_j} + \frac{194^4}{T_0} \cdot \frac{(16/150)^7}{1 - 16/150} < \frac{67}{1000}.
$$

Thus $D < m$, both cuts are strictly interior, and each split side $L \in \{A, B\}$ splits into parts in $[L(1 - e_j)/2,\, L(1 + e_j)/2]$.

**Strict level decrease and lower bound.** After scaling down, a child's short side is at most:

$$
\frac{m(1 + e_j)}{2 \cdot 97 \cdot 2^j} < \frac{150 \cdot 1.067}{194 \cdot 2^j} T_j < T_j,
$$

so each level $j$ is visited at most once along any root-to-leaf path, guaranteeing termination. For $j = 0$, the child's short side is at least $(1\,840\,000\,000 - 107\,972\,737)/(2 \cdot 107) > 8\,000\,000$; for $j \ge 1$, it is at least $0.933 T_0 \cdot 75^j / 388 > 8\,000\,000$.

**Aspect ratio.** Each split multiplies the aspect ratio by at most $(1 + e_j)/(1 - e_j)$. Since $\frac{1+a}{1-a}\frac{1+b}{1-b} \le \frac{1+a+b}{1-a-b}$ for $a, b \ge 0$ with $a + b < 1$, every leaf reached from an initial square has aspect ratio $< 1067/933 < 23/20$. Upon termination, the short side lies in $[8\,000\,000,\, T_0)$ and the long side is $< (23/20) T_0 = 2\,116\,000\,000$, matching **Statement R**.

**Size disjointness.** At any internal node, two distinct children (say scaled by $p$ and $q$) cannot share a square size: every tile from the first child is divisible by $p$, while every tile from the second child is a product of $q$, primes from strictly lower levels, and a leaf tile size from **Statement R**, none of which is divisible by $p$. Since the root splits into four nonempty children, every tile is strictly smaller than $n$. Squares with $8\,000\,000 \le n < T_0$ are handled directly by **Statement R**.

---

## 3. Arbitrary-Height Strips

Take pairwise coprime integers $22 \le c_1 < \dots < c_k \le 92$ with $3 \le k \le 5$, and set $W = \prod_i c_i$, $d_i = W / c_i$. For each $c_i$ and each nonzero residue $r \in \{1, \dots, c_i - 1\}$, the certificate provides a valid $c_i \times h_i(r)$ rectangle with $h_i(r) \equiv r \pmod{c_i}$ and all tiles strictly smaller than $c_i$. Let $h_i(0) = 0$ and $M_i = \max_r h_i(r)$.

For a target height interval $[L, U]$, whenever $\sum_i d_i M_i - W < L$, any $H \in [L, U]$ can be tiled in width $W$ by choosing $r_i \equiv H d_i^{-1} \pmod{c_i}$ and stacking the $i$-th rectangle scaled by $d_i$. The stacked height $Z = \sum_i d_i h_i(r_i)$ satisfies $Z \equiv H \pmod W$ and $Z < H + W$, hence $Z \le H$.

The remaining $(H - Z)/W \le \lfloor U/W \rfloor$ empty $W \times W$ squares are filled with up to two whole $W \times W$ squares plus scaled *reserve squares* of side $c_i c_j$ ($i < j$) whose tile sizes $t$ satisfy $c_i \nmid t$, $c_j \nmid t$, $t < 12\,416$, and $\gcd(t, P) = 1$, taken in lexicographic order of pairs $(i, j)$. Checking that at least $\max(0, \lfloor U/W \rfloor - 2)$ reserve pairs are available suffices.

**Internal collision-freedom.** For any tile size $z$ inside a strip, consider $I(z) = \{i : c_i \nmid z\}$. By pairwise coprimality, $I(z) = \emptyset$ for whole $W$-squares, $I(z) = \{i\}$ inside the $i$-th elementary rectangle, and $I(z) = \{i, j\}$ inside reserve pair $(i, j)$. Since these index subsets are pairwise distinct, no two components of a strip can share a side length.

---

## 4. Horizontal Strip Assembly (Covering Statement R)

For each strip, `verify.py` constructs a superset of all square sizes it can possibly use ($W$, all multiples $d_i, \dots, (c_i - 1)d_i$, and the scaled reserve-size supersets for the first $\max(0, \lfloor U/W \rfloor - 2)$ reserve pairs). Two strips are connected in the compatibility graph iff their size supersets are disjoint.

The height range $[8\,000\,000,\, 2\,116\,000\,000]$ is partitioned into 36 contiguous integer intervals $[L, U]$. For each interval, `widths.cpp` certifies that every integer width $X$ in $[\lfloor 20L/23 \rfloor,\, U]$ is the exact sum of widths of a clique of pairwise-compatible strips (of size $\ge 3$, so each strip width $W < X \le Y$). Across all 36 blocks, **3,594,455,040** width targets (counting overlaps between adjacent height bands) are checked with zero uncovered targets.

---

## 5. Small Squares ($22 \le n < 8\,000\,000$, Covering Statement S)

1. **$22 \le n \le 499$**: Explicit integer coordinates for all 478 squares are directly verified in `verify.py`.
2. **Perfect rectangles + alternating corner expansion**: Given a simple perfect squared rectangle $a \times b$ ($a > b$, distinct tiles $< b$), placing one copy in the top-left, a $90^\circ$-rotated copy in the bottom-right, a $b \times b$ square top-right, and an $a \times a$ square bottom-left yields a valid $(a + b) \times (a + b)$ tiling with independent corner choices $(u, v)$ at opposite outer corners. Iterating Friedman's corner-expansion step $(s, u, v) \mapsto (2s - u, v, s)$ whenever $d = s - u$ exceeds the previous maximum tile size preserves validity. `small.cpp` independently reconstructs and geometrically verifies all **223,971** perfect rectangles (from orders 9–20 of Squaring.net's catalog), runs all 16 initial corner choices, and marks all resulting sides and their integer multiples.
3. **12 individual prime gaps**: Twelve remaining prime side lengths (`5506199` through `7630163`) are tiled by explicit strip assemblies verified at exact height $n$.

Combining (1)–(3) covers every integer from $22$ to $7\,999\,999$ with zero gaps, establishing **Statement S** and completing the proof.
