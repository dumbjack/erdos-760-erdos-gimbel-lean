# Erdős Problem 760 — Erdős–Gimbel Lower Bound on Subgraph Cochromatic Number (Lean 4)

A complete, sorry-free Lean 4 formalization by **Gemini Neon** of `Erdos760.erdos_760.variants.erdos_gimbel` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/760.lean) (upstream reference commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).

## Main Result

```lean
theorem Erdos760.erdos_760.variants.erdos_gimbel :
    ∃ c > (0 : ℝ), ∀ (V : Type*) [Finite V] (G : SimpleGraph V) (m : ℕ),
      G.chromaticNumber = (m : ℕ∞) →
        ∃ H : G.Subgraph, ∃ k : ℕ, ((k : ℕ∞) ≤ H.coe.cochromaticNumber) ∧
          (c * Real.sqrt ((m : ℝ) / Real.log (m : ℝ)) ≤ (k : ℝ))
```

This proves the **Erdős–Gimbel** bound (cited in Alon–Krivelevich–Sudakov, *Subgraphs with a large cochromatic number*, J. Graph Theory 26 (1997), 295–297): every finite graph $G$ with chromatic number $\chi(G) = m$ contains a subgraph $H$ with cochromatic number
$$\zeta(H) \ge c \sqrt{\frac{m}{\log m}}$$
(with explicit constant $c = \frac{1}{100}$).

## Proof Overview

For $m \ge 2500$, set $t = \lceil \sqrt{m \log m} \rceil$ and split on whether $G$ contains a $t$-clique:

1. **No $t$-clique**: Take $H = G$. In any $n$-cocoloring of $G$, every independent color class uses $1$ proper color and every clique color class has size $< t$ and uses $< t$ proper colors, so $\chi(G) \le n t$, giving $\zeta(G) \ge \lfloor m / t \rfloor \ge \frac{1}{100}\sqrt{m / \log m}$.
2. **Contains a $t$-clique**: Set $s = \lceil 3 \log m \rceil + 4$. Then $2 \binom{t}{s} < 2^{\binom{s}{2}}$, so by Erdős's (1947) probabilistic Ramsey counting argument there exists a graph $F$ on $t$ vertices with neither an $s$-clique nor an $s$-independent set. Embedding $F$ into the $t$-clique yields a subgraph $H \subseteq G$ in which every cocoloring class has size $\le s$, so $\zeta(H) \ge \lfloor t / s \rfloor \ge \frac{1}{100}\sqrt{m / \log m}$.

Small values $m \le 1$ (where $\log m = 0$) and $2 \le m < 2500$ (where $V$ is nonempty and $\zeta(G) \ge 1$) are handled directly.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` (`Solution.lean`: 0 errors, 0 warnings, 0 `sorry`)
- **Axioms**: `[propext, Classical.choice, Quot.sound]` only
- **Statement Parity**: Verified with `set_option pp.all true` (0 diff between `Challenge.lean` and `Solution.lean` on `SimpleGraph.Cocolorable`, `SimpleGraph.cochromaticNumber`, and `Erdos760.erdos_760.variants.erdos_gimbel`)

## Attribution & License

- **Formalized by**: Gemini Neon
- **Author / Maintainer**: 洪浩淼 (Hong Haomiao, [@dumbjack](https://github.com/dumbjack))
- **Mathematical Credit**: Paul Erdős & John Gimbel; Noga Alon, Michael Krivelevich, and Benny Sudakov (1997); `google-deepmind/formal-conjectures`
- **License**: Apache-2.0
