/-
Copyright 2026 洪浩淼 (Hong Haomiao). Formalized by Gemini Neon.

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

Formalization by **Gemini Neon** of `Erdos760.erdos_760.variants.erdos_gimbel` from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/760.lean`,
commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).

We prove that there exists an absolute constant $c > 0$ (explicitly $c = 1/100$) such that
every finite graph $G$ with chromatic number $\chi(G) = m$ contains a subgraph $H$ with
cochromatic number $\zeta(H) \ge c \sqrt{m / \log m}$.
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

open SimpleGraph Finset

private lemma le_cochromaticNumber_of_forall {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : ∀ n, G.Cocolorable n → k ≤ n) :
    (k : ℕ∞) ≤ G.cochromaticNumber := by
  simp only [SimpleGraph.cochromaticNumber, le_iInf_iff]
  intro n hn
  exact Nat.cast_le.mpr (h n hn)

/-! ### Part 1: Erdős (1947) Probabilistic Ramsey Lemma -/

private lemma card_filter_eq_const_on {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (b : Bool) :
    (Finset.univ.filter (fun f : α → Bool => ∀ a ∈ A, f a = b)).card =
      2 ^ (Fintype.card α - A.card) := by
  let S := Finset.univ.filter (fun f : α → Bool => ∀ a ∈ A, f a = b)
  let e : {f : α → Bool // f ∈ S} ≃ ({a : α // a ∉ A} → Bool) :=
    { toFun := fun f x => f.1 x.1
      invFun := fun g =>
        ⟨fun a => if ha : a ∈ A then b else g ⟨a, ha⟩, by
          simp only [S, mem_filter, mem_univ, true_and]
          intro a ha
          simp [ha]⟩
      left_inv := by
        rintro ⟨f, hf⟩
        simp only [S, mem_filter, mem_univ, true_and] at hf
        ext a
        by_cases ha : a ∈ A
        · simp [ha, hf a ha]
        · simp [ha]
      right_inv := by
        intro g
        ext ⟨a, ha⟩
        simp [ha] }
  have h1 : S.card = Fintype.card {f : α → Bool // f ∈ S} := (Fintype.card_coe S).symm
  rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
  congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

private abbrev Pair (t : ℕ) := {e : Finset (Fin t) // e.card = 2}

private def graphOfBool {t : ℕ} (f : Pair t → Bool) : SimpleGraph (Fin t) where
  Adj u v := ∃ h : u ≠ v, f ⟨{u, v}, Finset.card_pair h⟩ = true
  symm := ⟨by
    rintro u v ⟨h, hf⟩
    refine ⟨h.symm, ?_⟩
    have hpair : ({v, u} : Finset (Fin t)) = {u, v} := Finset.pair_comm v u
    convert hf using 2
    exact Subtype.ext hpair⟩
  loopless := ⟨fun u ⟨h, _⟩ => h rfl⟩

private lemma exists_ramsey_free_graph (t s : ℕ)
    (hbound : 2 * Nat.choose t s < 2 ^ Nat.choose s 2) :
    ∃ F : SimpleGraph (Fin t),
      (∀ S : Finset (Fin t), S.card = s → ¬ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → F.Adj u v) ∧
      (∀ S : Finset (Fin t), S.card = s → ¬ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ F.Adj u v) := by
  classical
  let E := Fintype.card (Pair t)
  let edgesIn (S : Finset (Fin t)) : Finset (Pair t) :=
    Finset.univ.filter (fun p : Pair t => p.1 ⊆ S)
  have hedges_card : ∀ S : Finset (Fin t), (edgesIn S).card = Nat.choose S.card 2 := by
    intro S
    have hbij : (edgesIn S).card = (S.powersetCard 2).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [edgesIn, mem_filter, mem_univ, true_and] at hp
        exact Finset.mem_powersetCard.mpr ⟨hp, p.2⟩
      · intro p₁ _ p₂ _ h
        exact Subtype.ext h
      · intro e he
        rw [Finset.mem_powersetCard] at he
        exact ⟨⟨e, he.2⟩, by simp [edgesIn, he.1], rfl⟩
    rw [hbij, Finset.card_powersetCard]
  by_cases hst : s ≤ t
  · have hsE : Nat.choose s 2 ≤ E := by
      obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq (by simpa using hst : s ≤ (Finset.univ : Finset (Fin t)).card)
      calc Nat.choose s 2 = Nat.choose S.card 2 := by rw [hS.2]
        _ = (edgesIn S).card := (hedges_card S).symm
        _ ≤ Fintype.card (Pair t) := Finset.card_le_univ _
    let badClique (S : Finset (Fin t)) : Finset (Pair t → Bool) :=
      Finset.univ.filter (fun f => ∀ p ∈ edgesIn S, f p = true)
    let badIndep (S : Finset (Fin t)) : Finset (Pair t → Bool) :=
      Finset.univ.filter (fun f => ∀ p ∈ edgesIn S, f p = false)
    let bad : Finset (Pair t → Bool) :=
      ((Finset.univ : Finset (Fin t)).powersetCard s).biUnion (fun S => badClique S ∪ badIndep S)
    have hbad_card : bad.card < (Finset.univ : Finset (Pair t → Bool)).card := by
      have h1 : bad.card ≤ ∑ S ∈ (Finset.univ : Finset (Fin t)).powersetCard s,
          (badClique S ∪ badIndep S).card := Finset.card_biUnion_le
      have h2 : ∀ S ∈ (Finset.univ : Finset (Fin t)).powersetCard s,
          (badClique S ∪ badIndep S).card ≤ 2 * 2 ^ (E - Nat.choose s 2) := by
        intro S hS
        rw [Finset.mem_powersetCard] at hS
        have hc : (badClique S).card = 2 ^ (E - Nat.choose s 2) := by
          rw [card_filter_eq_const_on, hedges_card S, hS.2]
        have hi : (badIndep S).card = 2 ^ (E - Nat.choose s 2) := by
          rw [card_filter_eq_const_on, hedges_card S, hS.2]
        calc (badClique S ∪ badIndep S).card
            ≤ (badClique S).card + (badIndep S).card := Finset.card_union_le _ _
          _ = 2 * 2 ^ (E - Nat.choose s 2) := by rw [hc, hi]; ring
      have h3 : bad.card ≤ (2 * Nat.choose t s) * 2 ^ (E - Nat.choose s 2) := by
        calc bad.card
            ≤ ∑ S ∈ (Finset.univ : Finset (Fin t)).powersetCard s,
                (badClique S ∪ badIndep S).card := h1
          _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin t)).powersetCard s,
                2 * 2 ^ (E - Nat.choose s 2) := Finset.sum_le_sum h2
          _ = ((Finset.univ : Finset (Fin t)).powersetCard s).card *
                (2 * 2 ^ (E - Nat.choose s 2)) := Finset.sum_const_nat (fun _ _ => rfl)
          _ = Nat.choose t s * (2 * 2 ^ (E - Nat.choose s 2)) := by
                rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          _ = (2 * Nat.choose t s) * 2 ^ (E - Nat.choose s 2) := by ring
      have hpos : 0 < 2 ^ (E - Nat.choose s 2) := Nat.pos_of_ne_zero (by positivity)
      have h4 : (2 * Nat.choose t s) * 2 ^ (E - Nat.choose s 2) <
          2 ^ Nat.choose s 2 * 2 ^ (E - Nat.choose s 2) :=
        Nat.mul_lt_mul_of_pos_right hbound hpos
      have h5 : 2 ^ Nat.choose s 2 * 2 ^ (E - Nat.choose s 2) = 2 ^ E := by
        rw [← pow_add, Nat.add_sub_of_le hsE]
      have h6 : (Finset.univ : Finset (Pair t → Bool)).card = 2 ^ E := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
      omega
    obtain ⟨f, _, hf_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_card
    refine ⟨graphOfBool f, ?_, ?_⟩
    · intro S hScard hclique
      apply hf_not_bad
      rw [Finset.mem_biUnion]
      refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩, ?_⟩
      rw [Finset.mem_union]
      left
      simp only [badClique, mem_filter, mem_univ, true_and]
      intro p hp
      simp only [edgesIn, mem_filter, mem_univ, true_and] at hp
      obtain ⟨u, v, huv, hp_eq⟩ := Finset.card_eq_two.mp p.2
      have hu : u ∈ S := hp (hp_eq ▸ Finset.mem_insert_self u {v})
      have hv : v ∈ S := hp (hp_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      obtain ⟨_, hft⟩ := hclique u hu v hv huv
      convert hft using 2
      exact Subtype.ext hp_eq
    · intro S hScard hindep
      apply hf_not_bad
      rw [Finset.mem_biUnion]
      refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩, ?_⟩
      rw [Finset.mem_union]
      right
      simp only [badIndep, mem_filter, mem_univ, true_and]
      intro p hp
      simp only [edgesIn, mem_filter, mem_univ, true_and] at hp
      obtain ⟨u, v, huv, hp_eq⟩ := Finset.card_eq_two.mp p.2
      have hu : u ∈ S := hp (hp_eq ▸ Finset.mem_insert_self u {v})
      have hv : v ∈ S := hp (hp_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      have hnot := hindep u hu v hv huv
      have hff : f ⟨{u, v}, Finset.card_pair huv⟩ ≠ true := fun ht => hnot ⟨huv, ht⟩
      have hfb : f ⟨{u, v}, Finset.card_pair huv⟩ = false := Bool.eq_false_iff.mpr hff
      convert hfb using 2
      exact Subtype.ext hp_eq
  · -- If t < s, no subset of Fin t has cardinality s at all
    refine ⟨⊥, ?_, ?_⟩
    · intro S hScard _
      have := S.card_le_univ
      rw [Fintype.card_fin] at this
      omega
    · intro S hScard _
      have := S.card_le_univ
      rw [Fintype.card_fin] at this
      omega

/-! ### Part 2: Graph-Theoretic Reduction (No Large Clique vs. Large Clique) -/

private lemma colorable_mul_of_top_cocolorable_of_no_clique
    {V : Type*} [Finite V] {G : SimpleGraph V} {t n : ℕ} (ht : 0 < t)
    (hno : ∀ e : Fin t ↪ V, ¬ ∀ i j, i ≠ j → G.Adj (e i) (e j))
    (hcoc : (⊤ : G.Subgraph).coe.Cocolorable n) :
    G.Colorable (n * t) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨col, hcol⟩ := hcoc
  let colV : V → Fin n := fun v => col ⟨v, trivial⟩
  have hclass : ∀ i : Fin n,
      (∀ u v, colV u = i → colV v = i → ¬ G.Adj u v) ∨
      (∀ u v, colV u = i → colV v = i → u ≠ v → G.Adj u v) := by
    intro i
    rcases hcol i with hbot | htop
    · left
      intro u v hu hv hadj
      have h1 : ((⊤ : G.Subgraph).coe.induce {w | col w = i}).Adj
          ⟨⟨u, trivial⟩, hu⟩ ⟨⟨v, trivial⟩, hv⟩ := hadj
      rw [hbot] at h1
      exact h1
    · right
      intro u v hu hv hne
      have hne' : (⟨⟨u, trivial⟩, hu⟩ : {w : (⊤ : G.Subgraph).verts | col w = i}) ≠
          ⟨⟨v, trivial⟩, hv⟩ := fun heq => hne (congrArg (fun x => x.1.1) heq)
      have h1 : ((⊤ : G.Subgraph).coe.induce {w | col w = i}).Adj
          ⟨⟨u, trivial⟩, hu⟩ ⟨⟨v, trivial⟩, hv⟩ := by
        rw [htop]
        exact hne'
      exact h1
  -- For each color class i, assign a secondary color in Fin t
  have hsec : ∀ i : Fin n, ∃ g : V → Fin t,
      ∀ u v, colV u = i → colV v = i → G.Adj u v → g u ≠ g v := by
    intro i
    rcases hclass i with hindep | hclique
    · exact ⟨fun _ => ⟨0, ht⟩, fun u v hu hv hadj => (hindep u v hu hv hadj).elim⟩
    · let S : Finset V := Finset.univ.filter (fun v => colV v = i)
      have hScard : S.card < t := by
        by_contra hge
        push Not at hge
        let eqS := S.equivFin
        let emb : Fin t ↪ V :=
          ⟨fun j => (eqS.symm (Fin.castLE hge j)).1, fun j₁ j₂ heq => by
            have h1 : eqS.symm (Fin.castLE hge j₁) = eqS.symm (Fin.castLE hge j₂) :=
              Subtype.ext heq
            have h2 := eqS.symm.injective h1
            exact Fin.ext (by simpa using congrArg Fin.val h2)⟩
        apply hno emb
        intro a b hab
        have ha : colV (emb a) = i := (Finset.mem_filter.mp (eqS.symm (Fin.castLE hge a)).2).2
        have hb : colV (emb b) = i := (Finset.mem_filter.mp (eqS.symm (Fin.castLE hge b)).2).2
        exact hclique (emb a) (emb b) ha hb (emb.injective.ne hab)
      let eqS := S.equivFin
      refine ⟨fun v => if hv : v ∈ S then Fin.castLT (eqS ⟨v, hv⟩) (by omega) else ⟨0, ht⟩, ?_⟩
      intro u v hu hv hadj heq
      have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
      have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
      simp only [huS, hvS, ↓reduceDIte] at heq
      have hval : (eqS ⟨u, huS⟩).val = (eqS ⟨v, hvS⟩).val := by simpa using congrArg Fin.val heq
      have hfin : eqS ⟨u, huS⟩ = eqS ⟨v, hvS⟩ := Fin.ext hval
      have hsub := eqS.injective hfin
      exact G.ne_of_adj hadj (congrArg Subtype.val hsub)
  choose g hg using hsec
  let c : G.Coloring (Fin n × Fin t) :=
    Coloring.mk (fun v => (colV v, g (colV v) v)) (by
      intro u v hadj heq
      have h1 : colV u = colV v := congrArg Prod.fst heq
      have h2 : g (colV u) u = g (colV v) v := congrArg Prod.snd heq
      rw [← h1] at h2
      exact hg (colV u) u v rfl h1.symm hadj h2)
  exact ⟨Coloring.mk (fun v => finProdFinEquiv (c v)) (fun hadj heq =>
    c.valid hadj (finProdFinEquiv.injective heq))⟩

private lemma subgraph_cocolorable_bound_of_clique
    {V : Type*} {G : SimpleGraph V} {t s : ℕ}
    (e : Fin t ↪ V) (he : ∀ i j, i ≠ j → G.Adj (e i) (e j))
    (F : SimpleGraph (Fin t))
    (hF_cl : ∀ S : Finset (Fin t), S.card = s → ¬ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → F.Adj u v)
    (hF_in : ∀ S : Finset (Fin t), S.card = s → ¬ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ F.Adj u v) :
    ∃ H : G.Subgraph, ∀ n, H.coe.Cocolorable n → t ≤ n * s := by
  classical
  let H : G.Subgraph :=
    { verts := Set.range e
      Adj := fun u v => ∃ i j : Fin t, e i = u ∧ e j = v ∧ F.Adj i j
      adj_sub := by
        rintro u v ⟨i, j, rfl, rfl, hij⟩
        exact he i j (F.ne_of_adj hij)
      edge_vert := by
        rintro u v ⟨i, j, rfl, rfl, _⟩
        exact ⟨i, rfl⟩
      symm := ⟨by
        rintro u v ⟨i, j, rfl, rfl, hij⟩
        exact ⟨j, i, rfl, rfl, hij.symm⟩⟩ }
  refine ⟨H, fun n hcoc => ?_⟩
  obtain ⟨col, hcol⟩ := hcoc
  let colF : Fin t → Fin n := fun i => col ⟨e i, ⟨i, rfl⟩⟩
  have hcard_le : ∀ c : Fin n, (Finset.univ.filter (fun i : Fin t => colF i = c)).card ≤ s := by
    intro c
    let S := Finset.univ.filter (fun i : Fin t => colF i = c)
    by_contra hgt
    push Not at hgt
    obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt hgt)
    rcases hcol c with hbot | htop
    · apply hF_in S' hS'card
      intro u hu v hv _ hadj
      have huS : colF u = c := (Finset.mem_filter.mp (hS'sub hu)).2
      have hvS : colF v = c := (Finset.mem_filter.mp (hS'sub hv)).2
      have hHadj : (H.coe.induce {w | col w = c}).Adj
          ⟨⟨e u, ⟨u, rfl⟩⟩, huS⟩ ⟨⟨e v, ⟨v, rfl⟩⟩, hvS⟩ :=
        ⟨u, v, rfl, rfl, hadj⟩
      rw [hbot] at hHadj
      exact hHadj
    · apply hF_cl S' hS'card
      intro u hu v hv huv
      have huS : colF u = c := (Finset.mem_filter.mp (hS'sub hu)).2
      have hvS : colF v = c := (Finset.mem_filter.mp (hS'sub hv)).2
      have hne : (⟨⟨e u, ⟨u, rfl⟩⟩, huS⟩ : {w : H.verts | col w = c}) ≠
          ⟨⟨e v, ⟨v, rfl⟩⟩, hvS⟩ := fun heq =>
        huv (e.injective (congrArg (fun x => x.1.1) heq))
      have hHadj : (H.coe.induce {w | col w = c}).Adj
          ⟨⟨e u, ⟨u, rfl⟩⟩, huS⟩ ⟨⟨e v, ⟨v, rfl⟩⟩, hvS⟩ := by
        rw [htop]
        exact hne
      obtain ⟨i, j, hi, hj, hij⟩ := hHadj
      rw [← e.injective hi, ← e.injective hj]
      exact hij
  have hsum : t = ∑ c : Fin n, (Finset.univ.filter (fun i : Fin t => colF i = c)).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := colF) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  calc t = ∑ c : Fin n, (Finset.univ.filter (fun i : Fin t => colF i = c)).card := hsum
    _ ≤ ∑ _c : Fin n, s := Finset.sum_le_sum (fun c _ => hcard_le c)
    _ = n * s := by simp

/-! ### Part 3: Analytic Inequalities -/

private lemma log_two_gt_two_thirds : (2 : ℝ) / 3 < Real.log 2 := by
  have := Real.log_two_gt_d9
  linarith

private lemma log_gt_five_of_ge_2500 {m : ℕ} (hm : 2500 ≤ m) : (5 : ℝ) < Real.log (m : ℝ) := by
  have hm_real : (2500 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hexp : Real.exp 5 < (2500 : ℝ) := by
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h5]
    have hpos : (0 : ℝ) ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
    calc (Real.exp 1) ^ 5 < 3 ^ 5 := pow_lt_pow_left₀ h1 hpos (by norm_num)
      _ = 243 := by norm_num
      _ < 2500 := by norm_num
  have hlt : Real.exp 5 < (m : ℝ) := lt_of_lt_of_le hexp hm_real
  calc (5 : ℝ) = Real.log (Real.exp 5) := (Real.log_exp 5).symm
    _ < Real.log (m : ℝ) := Real.log_lt_log (Real.exp_pos 5) hlt

private lemma log_lt_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x < 2 * Real.sqrt x := by
  have hspos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hlog : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hspos
  have hsq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt (le_of_lt hx)]
    ring
  linarith

private lemma sqrt_div_log_ge_five {m : ℕ} (hm : 2500 ≤ m) :
    (5 : ℝ) ≤ Real.sqrt ((m : ℝ) / Real.log (m : ℝ)) := by
  have hm_real : (2500 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlog_pos : (0 : ℝ) < Real.log (m : ℝ) := lt_trans (by norm_num) (log_gt_five_of_ge_2500 hm)
  have hlog_lt : Real.log (m : ℝ) < 2 * Real.sqrt (m : ℝ) := log_lt_two_sqrt hm_pos
  have hsqrt_ge : (50 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 50)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hdiv : (25 : ℝ) ≤ (m : ℝ) / Real.log (m : ℝ) := by
    rw [le_div_iff₀ hlog_pos]
    have hsq : (m : ℝ) = Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
      (Real.mul_self_sqrt (le_of_lt hm_pos)).symm
    nlinarith
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma ramsey_condition_holds {m t s : ℕ} (hm : 2500 ≤ m)
    (ht_le : t ≤ m) (hs_ge : 3 * Real.log (m : ℝ) + 4 ≤ (s : ℝ)) :
    2 * Nat.choose t s < 2 ^ Nat.choose s 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : (2500 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hL_pos : (0 : ℝ) < Real.log (m : ℝ) := lt_trans (by norm_num) (log_gt_five_of_ge_2500 hm)
  have hs_real_ge4 : (4 : ℝ) ≤ (s : ℝ) := by linarith
  have hs_ge4 : 4 ≤ s := by exact_mod_cast hs_real_ge4
  have hlog2 : (2 : ℝ) / 3 < Real.log 2 := log_two_gt_two_thirds
  have hlog2_lt1 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hchoose_real : (Nat.choose s 2 : ℝ) = (s : ℝ) * ((s : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    have h2 : 2 ∣ s * (s - 1) := Nat.even_mul_pred_self s |>.two_dvd
    rw [Nat.cast_div h2 (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
    norm_num
  have hexp_lt : Real.log 2 + (s : ℝ) * Real.log (m : ℝ) < (Nat.choose s 2 : ℝ) * Real.log 2 := by
    have h1 : (s : ℝ) * ((s : ℝ) - 1) / 3 < (Nat.choose s 2 : ℝ) * Real.log 2 := by
      rw [hchoose_real]
      have hpos : (0 : ℝ) < (s : ℝ) * ((s : ℝ) - 1) := by nlinarith
      nlinarith
    have h2 : Real.log 2 + (s : ℝ) * Real.log (m : ℝ) < (s : ℝ) * ((s : ℝ) - 1) / 3 := by
      nlinarith
    linarith
  have hpow_lt_real : (2 : ℝ) * (m : ℝ) ^ s < (2 : ℝ) ^ Nat.choose s 2 := by
    have hLHS : Real.exp (Real.log 2 + (s : ℝ) * Real.log (m : ℝ)) = (2 : ℝ) * (m : ℝ) ^ s := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
        Real.exp_nat_mul, Real.exp_log hm_pos]
    have hRHS : Real.exp ((Nat.choose s 2 : ℝ) * Real.log 2) = (2 : ℝ) ^ Nat.choose s 2 := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [← hLHS, ← hRHS]
    exact Real.exp_lt_exp.mpr hexp_lt
  have hpow_lt_nat : 2 * m ^ s < 2 ^ Nat.choose s 2 := by
    exact_mod_cast hpow_lt_real
  have hchoose_le : Nat.choose t s ≤ m ^ s := by
    calc Nat.choose t s = t.descFactorial s / s.factorial := Nat.choose_eq_descFactorial_div_factorial t s
      _ ≤ t.descFactorial s := Nat.div_le_self _ _
      _ ≤ t ^ s := Nat.descFactorial_le_pow t s
      _ ≤ m ^ s := Nat.pow_le_pow_left ht_le s
  omega

/-! ### Part 4: Main Theorem -/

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
  refine ⟨(1 : ℝ) / 100, by norm_num, ?_⟩
  intro V _ G m hchi
  by_cases hm1 : m ≤ 1
  · -- Case m ≤ 1: log m = 0, so the RHS bound is 0
    refine ⟨⊤, 0, bot_le, ?_⟩
    have hlog : Real.log (m : ℝ) = 0 := by
      interval_cases m <;> simp
    simp [hlog]
  · push Not at hm1
    by_cases hm2500 : m < 2500
    · -- Case 2 ≤ m < 2500: V is nonempty so ζ(G) ≥ 1, and (1/100) * √(m / log m) ≤ 1
      refine ⟨⊤, 1, ?_, ?_⟩
      · apply le_cochromaticNumber_of_forall
        intro n hcoc
        by_contra hn
        have hn0 : n = 0 := by omega
        subst hn0
        obtain ⟨col, _⟩ := hcoc
        have hVempty : IsEmpty V := ⟨fun v => Fin.elim0 (col ⟨v, trivial⟩)⟩
        have hcol0 : G.Colorable 0 := ⟨Coloring.mk (fun v => IsEmpty.elim hVempty v)
          (fun {v _} _ => IsEmpty.elim hVempty v)⟩
        have hle0 : G.chromaticNumber ≤ (0 : ℕ∞) := SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol0
        rw [hchi] at hle0
        have hm0 : m ≤ 0 := Nat.cast_le.mp hle0
        omega
      · have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hlog2 : (1 : ℝ) / 2 < Real.log 2 := lt_trans (by norm_num) log_two_gt_two_thirds
        have hlogm : (1 : ℝ) / 2 < Real.log (m : ℝ) :=
          lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hm_real)
        have hm_lt : (m : ℝ) < 2500 := by exact_mod_cast hm2500
        have hdiv_le : (m : ℝ) / Real.log (m : ℝ) ≤ 100 ^ 2 := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        have hsqrt_le : Real.sqrt ((m : ℝ) / Real.log (m : ℝ)) ≤ 100 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]
          exact Real.sqrt_le_sqrt hdiv_le
        push_cast
        linarith
    · -- Case m ≥ 2500
      push Not at hm2500
      set L : ℝ := Real.log (m : ℝ)
      have hm_real : (2500 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2500
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have hL_gt5 : (5 : ℝ) < L := log_gt_five_of_ge_2500 hm2500
      have hL_pos : (0 : ℝ) < L := by linarith
      have hsqrt_ge5 : (5 : ℝ) ≤ Real.sqrt ((m : ℝ) / L) := sqrt_div_log_ge_five hm2500
      set t : ℕ := Nat.ceil (Real.sqrt ((m : ℝ) * L))
      have hprod_ge : (12500 : ℝ) ≤ (m : ℝ) * L := by nlinarith
      have hsqrt_prod_ge : (10 : ℝ) ≤ Real.sqrt ((m : ℝ) * L) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
        exact Real.sqrt_le_sqrt (by linarith)
      have ht_ge : Real.sqrt ((m : ℝ) * L) ≤ (t : ℝ) := Nat.le_ceil _
      have ht_pos : 0 < t := by
        have : (1 : ℝ) ≤ (t : ℝ) := by linarith
        exact_mod_cast (by linarith : (0 : ℝ) < (t : ℝ))
      have ht_le_two : (t : ℝ) ≤ 2 * Real.sqrt ((m : ℝ) * L) := by
        have hlt : (t : ℝ) < Real.sqrt ((m : ℝ) * L) + 1 :=
          Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
        linarith
      have hL_lt_m : L < (m : ℝ) := by
        have := Real.log_le_sub_one_of_pos hm_pos
        linarith
      have ht_le_m : t ≤ m := by
        refine Nat.ceil_le.mpr ?_
        calc Real.sqrt ((m : ℝ) * L) ≤ Real.sqrt ((m : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = (m : ℝ) := Real.sqrt_sq (le_of_lt hm_pos)
      by_cases hclique : ∃ e : Fin t ↪ V, ∀ i j, i ≠ j → G.Adj (e i) (e j)
      · -- Subcase B: G contains a clique of size t
        obtain ⟨e, he⟩ := hclique
        set s : ℕ := Nat.ceil (3 * L) + 4
        have hs_ge : 3 * L + 4 ≤ (s : ℝ) := by
          have h1 : 3 * L ≤ (Nat.ceil (3 * L) : ℝ) := Nat.le_ceil _
          simp only [s, Nat.cast_add, Nat.cast_ofNat]
          linarith
        have hs_le : (s : ℝ) ≤ 4 * L := by
          have h1 : (Nat.ceil (3 * L) : ℝ) < 3 * L + 1 :=
            Nat.ceil_lt_add_one (by linarith)
          simp only [s, Nat.cast_add, Nat.cast_ofNat]
          linarith
        have hs_pos : 0 < s := by omega
        have hramsey : 2 * Nat.choose t s < 2 ^ Nat.choose s 2 :=
          ramsey_condition_holds hm2500 ht_le_m hs_ge
        obtain ⟨F, hF_cl, hF_in⟩ := exists_ramsey_free_graph t s hramsey
        obtain ⟨H, hH⟩ := subgraph_cocolorable_bound_of_clique e he F hF_cl hF_in
        refine ⟨H, t / s, ?_, ?_⟩
        · apply le_cochromaticNumber_of_forall
          intro n hcoc
          exact Nat.div_le_of_le_mul (by linarith [hH n hcoc])
        · have hdiv_real : (t : ℝ) / (s : ℝ) - 1 ≤ ((t / s : ℕ) : ℝ) := by
            have h1 : t < (t / s + 1) * s := by
              have := Nat.lt_div_mul_add (a := t) hs_pos
              linarith
            have h2 : (t : ℝ) < ((t / s : ℕ) + 1) * (s : ℝ) := by exact_mod_cast h1
            have hs_rpos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
            rw [sub_le_iff_le_add, div_le_iff₀ hs_rpos]
            linarith
          have hratio : (1 : ℝ) / 4 * Real.sqrt ((m : ℝ) / L) ≤ (t : ℝ) / (s : ℝ) := by
            have hs_rpos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
            have hstep1 : Real.sqrt ((m : ℝ) * L) / (4 * L) ≤ (t : ℝ) / (s : ℝ) := by
              calc Real.sqrt ((m : ℝ) * L) / (4 * L)
                  ≤ (t : ℝ) / (4 * L) := div_le_div_of_nonneg_right ht_ge (by linarith)
                _ ≤ (t : ℝ) / (s : ℝ) := div_le_div_of_nonneg_left (by positivity) hs_rpos hs_le
            have hstep2 : Real.sqrt ((m : ℝ) * L) / (4 * L) = (1 : ℝ) / 4 * Real.sqrt ((m : ℝ) / L) := by
              rw [Real.sqrt_mul (le_of_lt hm_pos), Real.sqrt_div (le_of_lt hm_pos)]
              have hsqL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (le_of_lt hL_pos)
              have hsqL_ne : Real.sqrt L ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hL_pos)
              field_simp [hsqL_ne, ne_of_gt hL_pos]
              nlinarith
            linarith
          linarith
      · -- Subcase A: G has no clique of size t
        refine ⟨⊤, m / t, ?_, ?_⟩
        · apply le_cochromaticNumber_of_forall
          intro n hcoc
          have hcol : G.Colorable (n * t) :=
            colorable_mul_of_top_cocolorable_of_no_clique ht_pos (fun e h => hclique ⟨e, h⟩) hcoc
          have hle : G.chromaticNumber ≤ ((n * t : ℕ) : ℕ∞) :=
            SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol
          rw [hchi] at hle
          have hmn : m ≤ n * t := Nat.cast_le.mp hle
          exact Nat.div_le_of_le_mul (by linarith [hmn])
        · have hdiv_real : (m : ℝ) / (t : ℝ) - 1 ≤ ((m / t : ℕ) : ℝ) := by
            have h1 : m < (m / t + 1) * t := by
              have := Nat.lt_div_mul_add (a := m) ht_pos
              linarith
            have h2 : (m : ℝ) < ((m / t : ℕ) + 1) * (t : ℝ) := by exact_mod_cast h1
            have ht_rpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
            rw [sub_le_iff_le_add, div_le_iff₀ ht_rpos]
            linarith
          have hratio : (1 : ℝ) / 2 * Real.sqrt ((m : ℝ) / L) ≤ (m : ℝ) / (t : ℝ) := by
            have ht_rpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
            have hstep1 : (m : ℝ) / (2 * Real.sqrt ((m : ℝ) * L)) ≤ (m : ℝ) / (t : ℝ) :=
              div_le_div_of_nonneg_left (le_of_lt hm_pos) ht_rpos ht_le_two
            have hstep2 : (m : ℝ) / (2 * Real.sqrt ((m : ℝ) * L)) =
                (1 : ℝ) / 2 * Real.sqrt ((m : ℝ) / L) := by
              rw [Real.sqrt_mul (le_of_lt hm_pos), Real.sqrt_div (le_of_lt hm_pos)]
              have hsqm : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
                Real.mul_self_sqrt (le_of_lt hm_pos)
              have hsqm_ne : Real.sqrt (m : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hm_pos)
              have hsqL_ne : Real.sqrt L ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hL_pos)
              field_simp [hsqm_ne, hsqL_ne]
              nlinarith
            linarith
          linarith

end Erdos760
