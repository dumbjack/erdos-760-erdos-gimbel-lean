/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Erdős Problem 760 — Erdős–Gimbel Lower Bound on Subgraph Cochromatic Number

Target statement from `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/760.lean`, commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).
-/

@[expose] public section

namespace SimpleGraph

/--
`G.Cocolorable n` means that the vertices of `G` can be colored with `n` colors so that each
color class induces either an independent set or a complete graph.
-/
def Cocolorable {V : Type*} (G : SimpleGraph V) (n : ℕ) : Prop := ∃ coloring : V → Fin n,
  ∀ i, G.induce {v | coloring v = i} = ⊥ ∨ G.induce {v | coloring v = i} = ⊤

/--
The cochromatic number of a graph is the minimal number of colors needed to color its vertices
so that each color class induces either an independent set or a complete graph.
This is `⊤` (infinity) iff `G` isn't cocolorable with finitely many colors.
-/
noncomputable def cochromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred G.Cocolorable, (n : ℕ∞)

end SimpleGraph

namespace Erdos760

/--
A problem of Erdős and Gimbel, who proved that there must exist a subgraph $H$ with
$$
\zeta(H) \gg \left(\frac{m}{\log m}\right)^{1/2}.
$$
-/
theorem erdos_760.variants.erdos_gimbel :
    ∃ c > (0 : ℝ), ∀ (V : Type*) [Finite V] (G : SimpleGraph V) (m : ℕ),
      G.chromaticNumber = (m : ℕ∞) →
        ∃ H : G.Subgraph, ∃ k : ℕ, ((k : ℕ∞) ≤ H.coe.cochromaticNumber) ∧
          (c * Real.sqrt ((m : ℝ) / Real.log (m : ℝ)) ≤ (k : ℝ)) := by
  sorry

end Erdos760
