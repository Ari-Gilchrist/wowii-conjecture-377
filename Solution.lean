module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Multiset.Sort
public import W377.Tree
public import W377.Median
public import W377.Cycles
import Mathlib.Tactic

/-!
# Written on the Wall II, Conjecture 377 — proof

The statement and definitions are identical to `Challenge.lean`. See `PROOF.md` for the informal
proof that is formalised here.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace WrittenOnTheWallII.GraphConjecture377

open SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The total domination number `γ_t(G)`: the least size of a set `D` such that every vertex is
adjacent to some vertex of `D` (and `0` if no such set exists). -/
noncomputable def totalDominationNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ D : Finset V, D.card = k ∧ ∀ v, ∃ u ∈ D, G.Adj v u}

/-- The set `M` of vertices of maximum degree. -/
def maxDegreeVertices (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  univ.filter fun v => G.degree v = G.maxDegree

/-- The number of isolated vertices of the subgraph induced by `S`. -/
def isolatesOfInduced (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  (S.filter fun v => ∀ u ∈ S, ¬ G.Adj v u).card

/-- The upper median of the degree sequence: the entry of index `⌊n/2⌋` (counting from `0`) of the
degree sequence sorted in non-decreasing order. For odd `n` this is the median `d_{(n+1)/2}`, for
even `n` the upper median `d_{n/2+1}`. -/
def upperMedianDegree (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ((univ.val.map fun v => G.degree v).sort (· ≤ ·)).getD (Fintype.card V / 2) 0

/-! ### Auxiliary counting lemmas -/

section aux

variable (T : SimpleGraph V) [DecidableRel T.Adj]

lemma sum_degree_tree (hT : T.IsTree) : ∑ v, T.degree v + 2 = 2 * Fintype.card V := by
  rw [sum_degrees_eq_twice_card_edges, ← hT.card_edgeFinset]; ring

/-- Every vertex has a neighbour in a total dominating set `D`, so `n ≤ ∑_{d ∈ D} deg d`. -/
lemma card_le_sum_degree (D : Finset V) (hD : ∀ v, ∃ u ∈ D, T.Adj v u) :
    Fintype.card V ≤ ∑ d ∈ D, T.degree d := by
  have h := W377.sum_card_inter_comm (G := T) D univ
  have h1 : ∑ d ∈ D, T.degree d = ∑ d ∈ D, (T.neighborFinset d ∩ univ).card := by
    refine sum_congr rfl fun d _ => ?_
    rw [inter_univ, card_neighborFinset_eq_degree]
  rw [h1, h, ← card_univ, card_eq_sum_ones]
  refine sum_le_sum fun v _ => ?_
  obtain ⟨u, huD, hvu⟩ := hD v
  exact card_pos.mpr ⟨u, mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hvu, huD⟩⟩

/-- The degrees of an independent set account for at most half of the degree sum. -/
lemma two_mul_sum_degree_indep (H : Finset V) (hH : ∀ a ∈ H, ∀ b ∈ H, ¬ T.Adj a b) :
    2 * ∑ h ∈ H, T.degree h ≤ ∑ v, T.degree v := by
  have hsplit : ∑ v, T.degree v = ∑ h ∈ H, T.degree h + ∑ w ∈ Hᶜ, T.degree w :=
    (sum_add_sum_compl H _).symm
  have h1 : ∑ h ∈ H, T.degree h = ∑ h ∈ H, (T.neighborFinset h ∩ Hᶜ).card := by
    refine sum_congr rfl fun h hh => ?_
    rw [← card_neighborFinset_eq_degree]
    congr 1
    ext x
    simp only [mem_inter, mem_compl, mem_neighborFinset]
    constructor
    · intro hx; exact ⟨hx, fun hxH => hH h hh x hxH hx⟩
    · exact fun hx => hx.1
  have h2 : ∑ h ∈ H, (T.neighborFinset h ∩ Hᶜ).card = ∑ w ∈ Hᶜ, (T.neighborFinset w ∩ H).card :=
    W377.sum_card_inter_comm H Hᶜ
  have h3 : ∑ w ∈ Hᶜ, (T.neighborFinset w ∩ H).card ≤ ∑ w ∈ Hᶜ, T.degree w := by
    refine sum_le_sum fun w _ => ?_
    rw [← card_neighborFinset_eq_degree]
    exact card_le_card inter_subset_left
  omega

lemma card_filter_map_degree (x : ℕ) :
    ((univ.val.map fun v => T.degree v).filter (· ≤ x)).card =
      (univ.filter fun v => T.degree v ≤ x).card := by
  rw [Multiset.filter_map, Multiset.card_map]
  rfl

/-- The upper median is at most `x` as soon as more than `⌊n/2⌋` degrees are at most `x`. -/
lemma upperMedianDegree_le (x : ℕ)
    (h : Fintype.card V / 2 < (univ.filter fun v => T.degree v ≤ x).card) :
    upperMedianDegree T ≤ x := by
  unfold upperMedianDegree
  apply W377.getD_le_of_lt_card_filter
  rw [card_filter_map_degree]
  exact h

lemma card_nbr_inter_eq_sum (x : V) (S : Finset V) :
    (T.neighborFinset x ∩ S).card = ∑ y ∈ S, if T.Adj x y then 1 else 0 := by
  rw [← card_filter]
  congr 1
  ext y
  simp [mem_neighborFinset, and_comm]

lemma eq_one_of_sum_le_card (s : Finset V) (f : V → ℕ) (h1 : ∀ x ∈ s, 1 ≤ f x)
    (h : ∑ x ∈ s, f x ≤ s.card) : ∀ x ∈ s, f x = 1 := by
  intro x hx
  by_contra hne
  have h2 : 2 ≤ f x := by have := h1 x hx; omega
  have h3 := sum_erase_add s f hx
  have h4 : (s.erase x).card ≤ ∑ y ∈ s.erase x, f y := by
    rw [card_eq_sum_ones]; exact sum_le_sum fun y hy => h1 y (mem_of_mem_erase hy)
  have h5 := card_erase_add_one hx
  omega

lemma eq_one_of_card_le_sum (s : Finset V) (f : V → ℕ) (h1 : ∀ x ∈ s, f x ≤ 1)
    (h : s.card ≤ ∑ x ∈ s, f x) : ∀ x ∈ s, f x = 1 := by
  intro x hx
  by_contra hne
  have h2 : f x = 0 := by have := h1 x hx; omega
  have h3 := sum_erase_add s f hx
  have h4 : ∑ y ∈ s.erase x, f y ≤ (s.erase x).card := by
    rw [card_eq_sum_ones]; exact sum_le_sum fun y hy => h1 y (mem_of_mem_erase hy)
  have h5 := card_erase_add_one hx
  omega

/-- Three vertices cannot each have exactly one neighbour among them. -/
lemma no_perfect_matching_three (D : Finset V) (hD3 : D.card = 3)
    (h : ∀ v ∈ D, (T.neighborFinset v ∩ D).card = 1) : False := by
  obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := card_eq_three.mp hD3
  have hp := h p (by simp)
  have hq := h q (by simp)
  have hr := h r (by simp)
  rw [card_nbr_inter_eq_sum] at hp hq hr
  rw [sum_insert (by simp [hpq, hpr]), sum_insert (by simp [hqr]), sum_singleton] at hp hq hr
  have e1 := T.adj_comm p q
  have e2 := T.adj_comm p r
  have e3 := T.adj_comm q r
  simp only [SimpleGraph.irrefl, if_false] at hp hq hr
  by_cases h1 : T.Adj p q <;> by_cases h2 : T.Adj p r <;> by_cases h3 : T.Adj q r <;>
    simp_all

end aux

/-- The final configuration in the case `Δ = 3`, `|D₂| = 2` contains a cycle of length four or
five, which is impossible in a tree. -/
lemma final_config (T : SimpleGraph V) (hac : T.IsAcyclic) (D : Finset V)
    (hD : ∀ v, ∃ u ∈ D, T.Adj v u) {v0 w v v' u : V} (hv0D : v0 ∉ D) (hwD : w ∈ D)
    (hvD : v ∈ D) (hv'D : v' ∈ D) (huD : u ∈ D)
    (hDmem : ∀ x ∈ D, x = w ∨ x = u ∨ x = v ∨ x = v')
    (hv0w : T.Adj v0 w) (hwv : T.Adj w v) (huv' : T.Adj u v')
    (hwnbr : ∀ x, T.Adj w x → x = v0 ∨ x = v)
    {a b : V} (hab : a ≠ b) (hv0a : T.Adj v0 a) (hv0b : T.Adj v0 b) (haD : a ∉ D)
    (hbD : b ∉ D) : False := by
  have hdom : ∀ y, T.Adj v0 y → y ∉ D → ∃ x, T.Adj y x ∧ (x = v' ∨ x = u) := by
    intro y hy hyD
    obtain ⟨x, hxD, hyx⟩ := hD y
    refine ⟨x, hyx, ?_⟩
    rcases hDmem x hxD with rfl | rfl | rfl | rfl
    · rcases hwnbr y hyx.symm with h | h
      · exact absurd (h ▸ hy) (T.irrefl)
      · exact absurd (h ▸ hvD) hyD
    · exact Or.inr rfl
    · exact (W377.no_cycle4 hac hv0w hwv hyx.symm hy.symm
        (fun h => hv0D (h ▸ hvD)) (fun h => hyD (h ▸ hwD))).elim
    · exact Or.inl rfl
  obtain ⟨xa, haxa, hxa⟩ := hdom a hv0a haD
  obtain ⟨xb, hbxb, hxb⟩ := hdom b hv0b hbD
  have hxaD : xa ∈ D := by rcases hxa with rfl | rfl <;> assumption
  have hxbD : xb ∈ D := by rcases hxb with rfl | rfl <;> assumption
  by_cases hxx : xa = xb
  · subst hxx
    exact W377.no_cycle4 hac hv0a haxa hbxb.symm hv0b.symm (fun h => hv0D (h ▸ hxaD)) hab
  · have hxaxb : T.Adj xa xb := by
      rcases hxa with rfl | rfl <;> rcases hxb with rfl | rfl
      · exact absurd rfl hxx
      · exact huv'.symm
      · exact huv'
      · exact absurd rfl hxx
    exact W377.no_cycle5 hac hv0a haxa hxaxb hbxb.symm hv0b.symm
      (fun h => hv0D (h ▸ hxaD)) (fun h => hv0D (h ▸ hxbD)) (fun h => haD (h ▸ hxbD)) hab
      (fun h => hbD (h ▸ hxaD))

/-! ### The main theorem -/

set_option maxHeartbeats 1600000 in
theorem conjecture377 (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 2 < Fintype.card V) :
    isolatesOfInduced T (maxDegreeVertices T) + upperMedianDegree T ≤ totalDominationNumber T := by
  classical
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hc := hT.connected
  set n := Fintype.card V with hn_def
  set Δ := T.maxDegree with hΔ
  set M := maxDegreeVertices T with hM
  set H := M.filter (fun v => ∀ u ∈ M, ¬ T.Adj v u) with hH
  set k := H.card with hk
  have hkdef : isolatesOfInduced T M = k := rfl
  rw [hkdef]
  set γ := totalDominationNumber T with hγ
  -- basic degree facts
  have hdeg1 : ∀ v, 1 ≤ T.degree v := fun v => W377.one_le_degree hc v
  have hdegle : ∀ v, T.degree v ≤ Δ := fun v => T.degree_le_maxDegree v
  have hHM : ∀ h ∈ H, h ∈ M := fun h hh => (mem_filter.mp hh).1
  have hdegH : ∀ h ∈ H, T.degree h = Δ := fun h hh => (mem_filter.mp (hHM h hh)).2
  have hindep : ∀ a ∈ H, ∀ b ∈ H, ¬ T.Adj a b := fun a ha b hb =>
    (mem_filter.mp ha).2 b (hHM b hb)
  have hnbrH : ∀ h ∈ H, ∀ x, T.Adj h x → T.degree x < Δ := by
    intro h hh x hx
    have hxM : x ∉ M := fun hxM => (mem_filter.mp hh).2 x hxM hx
    have : T.degree x ≠ Δ := fun h' => hxM (mem_filter.mpr ⟨mem_univ _, h'⟩)
    exact lt_of_le_of_ne (hdegle x) this
  have hsum := sum_degree_tree T hT
  -- a minimum total dominating set
  have hU : ∀ v, ∃ u ∈ (univ : Finset V), T.Adj v u := fun v => by
    obtain ⟨u, hu⟩ := W377.exists_adj_of_connected hc v
    exact ⟨u, mem_univ _, hu⟩
  have hmem : γ ∈ {k | ∃ D : Finset V, D.card = k ∧ ∀ v, ∃ u ∈ D, T.Adj v u} :=
    Nat.sInf_mem ⟨_, univ, rfl, hU⟩
  obtain ⟨D₀, hD₀c, hD₀⟩ := hmem
  have hγle : ∀ D : Finset V, (∀ v, ∃ u ∈ D, T.Adj v u) → γ ≤ D.card :=
    fun D hD => Nat.sInf_le ⟨D, rfl, hD⟩
  -- `γ ≥ 2`
  have hγ2 : 2 ≤ γ := by
    obtain ⟨v, -⟩ : ∃ v, v ∈ (univ : Finset V) := ⟨Classical.arbitrary V, mem_univ _⟩
    obtain ⟨u, huD, hvu⟩ := hD₀ v
    obtain ⟨w, hwD, huw⟩ := hD₀ u
    have : 1 < D₀.card := one_lt_card.mpr ⟨u, huD, w, hwD, huw.ne⟩
    omega
  /- Part A: `γ ≥ k + 1`. -/
  have hΔ1 : 1 ≤ Δ := (hdeg1 (Classical.arbitrary V)).trans (hdegle _)
  have hkΔ : k * Δ + 1 ≤ n := by
    have h1 := two_mul_sum_degree_indep T H hindep
    have h2 : ∑ h ∈ H, T.degree h = k * Δ := by
      rw [sum_congr rfl hdegH, sum_const, smul_eq_mul]
    omega
  have hnγ : n ≤ γ * Δ := by
    have h1 := card_le_sum_degree T D₀ hD₀
    have h2 : ∑ d ∈ D₀, T.degree d ≤ D₀.card * Δ := by
      calc ∑ d ∈ D₀, T.degree d ≤ ∑ _d ∈ D₀, Δ := sum_le_sum fun d _ => hdegle d
        _ = D₀.card * Δ := by rw [sum_const, smul_eq_mul]
    rw [hD₀c] at h2
    omega
  have hA : k + 1 ≤ γ := by
    have : k * Δ < γ * Δ := by omega
    exact Nat.lt_of_mul_lt_mul_right this
  /- Leaves and vertices of degree at least three. -/
  set L := univ.filter fun v => T.degree v = 1 with hL
  set B3 := univ.filter fun v => 3 ≤ T.degree v with hB3
  have hLB3 : B3.card + 2 ≤ L.card := by
    have hpt : ∀ v, 2 + (if 3 ≤ T.degree v then 1 else 0) ≤
        T.degree v + (if T.degree v = 1 then 1 else 0) := by
      intro v
      have := hdeg1 v
      split_ifs <;> omega
    have h1 := sum_le_sum fun v (_ : v ∈ (univ : Finset V)) => hpt v
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, smul_eq_mul, sum_boole,
      sum_boole] at h1
    simp only [Nat.cast_id] at h1
    rw [← hL, ← hB3] at h1
    omega
  have hLB3n : L.card + B3.card ≤ n := by
    rw [← card_union_of_disjoint]
    · exact card_le_univ _
    · rw [disjoint_filter]; intro v _ h1 h2; omega
  have hup2 : upperMedianDegree T ≤ 2 := by
    apply upperMedianDegree_le
    have hcompl : (univ.filter fun v => T.degree v ≤ 2) = B3ᶜ := by
      ext v; simp [hB3]; omega
    rw [hcompl, card_compl]
    omega
  by_cases hLbig : n / 2 < L.card
  · -- leaves form a majority: the upper median is `1`
    have hup1 : upperMedianDegree T ≤ 1 := by
      apply upperMedianDegree_le
      have : (univ.filter fun v => T.degree v ≤ 1) = L := by
        ext v
        simp only [mem_filter, mem_univ, true_and, hL]
        have := hdeg1 v
        omega
      rw [this]; exact hLbig
    omega
  /- Part B: leaves are not a majority, so we need `γ ≥ k + 2`. -/
  push Not at hLbig
  suffices hB : k + 2 ≤ γ by omega
  by_contra hcon
  push Not at hcon
  have hγk : γ = k + 1 := by omega
  -- `T` is not a star
  have hstar : ∀ s ℓ, T.Adj s ℓ → T.degree ℓ = 1 → ∃ x, T.Adj s x ∧ T.degree x ≠ 1 := by
    intro s ℓ _ _
    by_contra hno
    push Not at hno
    have hd := W377.dist_le_one_of_star hc hno
    have hsub : (univ.erase s) ⊆ L := by
      intro v hv
      have hvs : v ≠ s := (mem_erase.mp hv).1
      have h1 : T.dist s v ≤ 1 := hd v
      have h2 : T.dist s v ≠ 0 := by
        intro h0
        rcases (hc s v).dist_eq_zero_iff.mp h0 with h
        exact hvs h.symm
      have hadj : T.Adj s v := dist_eq_one_iff_adj.mp (by omega)
      exact mem_filter.mpr ⟨mem_univ _, hno v hadj⟩
    have := card_le_card hsub
    rw [card_erase_of_mem (mem_univ _), card_univ] at this
    omega
  obtain ⟨D, hDc, hD, hDl⟩ := W377.exists_tds_no_leaf hstar _ D₀ rfl hD₀
  have hDγ : D.card = γ := le_antisymm (hDc.trans hD₀c.le) (hγle D hD)
  set I := univ.filter fun v => T.degree v ≠ 1 with hI
  have hLI : L.card + I.card = n := by
    rw [← card_union_of_disjoint, hn_def, ← card_univ]
    · congr 1; ext v; simp only [hL, hI, mem_union, mem_filter, mem_univ, true_and]; tauto
    · rw [disjoint_filter]; intro v _ h1 h2; exact h2 h1
  have hLleI : L.card ≤ I.card := by omega
  rcases (show Δ ≤ 2 ∨ Δ = 3 ∨ 4 ≤ Δ by omega) with hΔ2 | hΔ3 | hΔ4
  · -- `Δ ≤ 2`: there is no isolated hub, so `γ = 1`, which is impossible
    have hk0 : k = 0 := by
      rw [hk, card_eq_zero, eq_empty_iff_forall_notMem]
      intro h hh
      have hall : ∀ x, T.Adj h x → T.degree x = 1 := by
        intro x hx
        have := hnbrH h hh x hx
        have := hdeg1 x
        omega
      obtain ⟨x, hx⟩ := W377.exists_adj_of_connected hc h
      obtain ⟨y, hy, hy1⟩ := hstar h x hx (hall x hx)
      exact hy1 (hall y hy)
    omega
  · -- `Δ = 3`
    have hdegD : ∀ d ∈ D, T.degree d = 2 ∨ T.degree d = 3 := fun d hd => by
      have := hDl d hd; have := hdeg1 d; have := hdegle d; omega
    set D2 := D.filter (fun v => T.degree v = 2) with hD2
    set D3 := D.filter (fun v => T.degree v = 3) with hD3
    have hD23d : Disjoint D2 D3 := by
      rw [disjoint_filter]; intro v _ h1 h2; omega
    have hD23u : D2 ∪ D3 = D := by
      ext v; simp only [hD2, hD3, mem_union, mem_filter]
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
      · intro hv; rcases hdegD v hv with h | h
        · exact Or.inl ⟨hv, h⟩
        · exact Or.inr ⟨hv, h⟩
    have hD23 : D2.card + D3.card = D.card := by
      rw [← card_union_of_disjoint hD23d, hD23u]
    -- the domination count
    set A := ∑ v ∈ D, (T.neighborFinset v ∩ D).card with hAdef
    set Bc := ∑ v ∈ Dᶜ, (T.neighborFinset v ∩ D).card with hBdef
    have hAB : ∑ d ∈ D, T.degree d = A + Bc := by
      have h1 : ∑ d ∈ D, T.degree d = ∑ d ∈ D, (T.neighborFinset d ∩ univ).card := by
        refine sum_congr rfl fun d _ => ?_
        rw [inter_univ, card_neighborFinset_eq_degree]
      rw [h1, W377.sum_card_inter_comm D univ, ← sum_add_sum_compl D]
    have hdD : ∑ d ∈ D, T.degree d = 2 * D2.card + 3 * D3.card := by
      rw [← hD23u, sum_union hD23d]
      have h2 : ∑ d ∈ D2, T.degree d = 2 * D2.card := by
        rw [sum_congr rfl fun d hd => (mem_filter.mp hd).2, sum_const, smul_eq_mul, mul_comm]
      have h3 : ∑ d ∈ D3, T.degree d = 3 * D3.card := by
        rw [sum_congr rfl fun d hd => (mem_filter.mp hd).2, sum_const, smul_eq_mul, mul_comm]
      rw [h2, h3]
    have hAge : D.card ≤ A := by
      rw [card_eq_sum_ones]
      refine sum_le_sum fun v _ => ?_
      obtain ⟨u, huD, hvu⟩ := hD v
      exact card_pos.mpr ⟨u, mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hvu, huD⟩⟩
    have hBge : Dᶜ.card ≤ Bc := by
      rw [card_eq_sum_ones]
      refine sum_le_sum fun v _ => ?_
      obtain ⟨u, huD, hvu⟩ := hD v
      exact card_pos.mpr ⟨u, mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hvu, huD⟩⟩
    have hDc : D.card + Dᶜ.card = n := by rw [card_compl]; have := card_le_univ D; omega
    -- degree classes
    set N2 := univ.filter (fun v => T.degree v = 2) with hN2
    set V3 := univ.filter (fun v => T.degree v = 3) with hV3
    have hcls : L.card + N2.card + V3.card = n ∧
        L.card + 2 * N2.card + 3 * V3.card + 2 = 2 * n := by
      have hu : L ∪ N2 ∪ V3 = univ := by
        ext v; simp only [hL, hN2, hV3, mem_union, mem_filter, mem_univ, true_and, iff_true]
        have := hdeg1 v; have := hdegle v; omega
      have hd1 : Disjoint L N2 := by rw [disjoint_filter]; intro v _ h1 h2; omega
      have hd2 : Disjoint (L ∪ N2) V3 := by
        rw [disjoint_union_left]; constructor <;> rw [disjoint_filter] <;> intro v _ h1 h2 <;> omega
      have hcard : (L ∪ N2 ∪ V3).card = L.card + N2.card + V3.card := by
        rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1]
      refine ⟨by rw [← hcard, hu, card_univ], ?_⟩
      have hs : ∑ v, T.degree v = ∑ v ∈ L, T.degree v + ∑ v ∈ N2, T.degree v +
          ∑ v ∈ V3, T.degree v := by
        rw [← sum_union hd1, ← sum_union hd2, hu]
      have e1 : ∑ v ∈ L, T.degree v = L.card := by
        rw [sum_congr rfl fun d hd => (mem_filter.mp hd).2, sum_const, smul_eq_mul, mul_one]
      have e2 : ∑ v ∈ N2, T.degree v = 2 * N2.card := by
        rw [sum_congr rfl fun d hd => (mem_filter.mp hd).2, sum_const, smul_eq_mul, mul_comm]
      have e3 : ∑ v ∈ V3, T.degree v = 3 * V3.card := by
        rw [sum_congr rfl fun d hd => (mem_filter.mp hd).2, sum_const, smul_eq_mul, mul_comm]
      omega
    have hIcl : I.card = N2.card + V3.card := by have := hcls.1; omega
    -- hubs
    have hHV3 : H ⊆ V3 := fun h hh => mem_filter.mpr ⟨mem_univ _, (hdegH h hh).trans hΔ3⟩
    set Hin := H ∩ D with hHin
    set Rest := (V3 \ H) ∩ D with hRest
    have hD3eq : D3 = Hin ∪ Rest := by
      ext v; simp only [hD3, hHin, hRest, hV3, mem_filter, mem_inter, mem_union, mem_sdiff,
        mem_univ, true_and]
      constructor
      · rintro ⟨hvD, hv3⟩
        by_cases hvH : v ∈ H
        · exact Or.inl ⟨hvH, hvD⟩
        · exact Or.inr ⟨⟨hv3, hvH⟩, hvD⟩
      · rintro (⟨hvH, hvD⟩ | ⟨⟨hv3, -⟩, hvD⟩)
        · exact ⟨hvD, (hdegH v hvH).trans hΔ3⟩
        · exact ⟨hvD, hv3⟩
    have hD3card : D3.card = Hin.card + Rest.card := by
      rw [hD3eq, card_union_of_disjoint]
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (mem_sdiff.mp (mem_inter.mp h2).1).2 (mem_inter.mp h1).1
    have hRestle : Rest.card ≤ V3.card - k := by
      calc Rest.card ≤ (V3 \ H).card := card_le_card inter_subset_left
        _ = V3.card - k := card_sdiff_of_subset hHV3
    have hHinle : Hin.card ≤ k := card_le_card inter_subset_left
    have hkV3 : k ≤ V3.card := card_le_card hHV3
    -- every hub has a neighbour in `D2`
    have hhubD2 : ∀ h ∈ H, 1 ≤ (T.neighborFinset h ∩ D2).card := by
      intro h hh
      obtain ⟨w, hwD, hhw⟩ := hD h
      have h1 := hnbrH h hh w hhw
      have h2 := hDl w hwD
      have h3 := hdeg1 w
      have hw2 : w ∈ D2 := mem_filter.mpr ⟨hwD, by omega⟩
      exact card_pos.mpr ⟨w, mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hhw, hw2⟩⟩
    have hkD2 : k ≤ 2 * D2.card := by
      have h1 : k ≤ ∑ h ∈ H, (T.neighborFinset h ∩ D2).card := by
        rw [hk, card_eq_sum_ones]; exact sum_le_sum hhubD2
      rw [W377.sum_card_inter_comm H D2] at h1
      have h2 : ∑ w ∈ D2, (T.neighborFinset w ∩ H).card ≤ ∑ w ∈ D2, 2 := by
        refine sum_le_sum fun w hw => ?_
        rw [← (mem_filter.mp hw).2, ← card_neighborFinset_eq_degree]
        exact card_le_card inter_subset_left
      rw [sum_const, smul_eq_mul] at h2
      omega
    rw [hDγ, hγk] at hD23 hDc
    have h3k : 3 * k + 1 ≤ n := by rw [hΔ3] at hkΔ; omega
    have hc1 := hcls.1
    have hc2 := hcls.2
    have hN2 : 2 ≤ N2.card := by have := hcls.2; omega
    rcases (show D2.card = 0 ∨ D2.card = 1 ∨ D2.card = 2 ∨ 3 ≤ D2.card by omega) with
      h0 | h1 | h2 | h3
    · omega
    · -- `|D2| = 1`: then `D` would be a perfect matching on three vertices
      have hA : A = D.card := by have := hcls.2; omega
      have hDcard : D.card = 3 := by have := hcls.2; omega
      exact no_perfect_matching_three T D hDcard
        (eq_one_of_sum_le_card D _ (fun v _ => by
          obtain ⟨u, huD, hvu⟩ := hD v
          exact card_pos.mpr ⟨u, mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hvu, huD⟩⟩)
          (by rw [← hAdef]; omega))
    · -- `|D2| = 2`
      have hA : A = D.card := by have := hcls.2; omega
      have hB : Bc = Dᶜ.card := by have := hcls.2; omega
      have hDone : ∀ v ∈ D, (T.neighborFinset v ∩ D).card = 1 :=
        eq_one_of_sum_le_card D _ (fun v _ => by
          obtain ⟨u, huD, hvu⟩ := hD v
          exact card_pos.mpr ⟨u, mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hvu, huD⟩⟩)
          (by rw [← hAdef]; omega)
      have hDcone : ∀ v ∈ Dᶜ, (T.neighborFinset v ∩ D).card = 1 :=
        eq_one_of_sum_le_card Dᶜ _ (fun v _ => by
          obtain ⟨u, huD, hvu⟩ := hD v
          exact card_pos.mpr ⟨u, mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hvu, huD⟩⟩)
          (by rw [← hBdef]; omega)
      -- each vertex of `D2` has at most one neighbour in `Hin`
      have hD2le : ∀ w ∈ D2, (T.neighborFinset w ∩ Hin).card ≤ 1 := by
        intro w hw
        rw [← hDone w (mem_filter.mp hw).1]
        exact card_le_card (inter_subset_inter_left inter_subset_right)
      have hHinD2 : Hin.card ≤ D2.card := by
        have h1 : Hin.card ≤ ∑ h ∈ Hin, (T.neighborFinset h ∩ D2).card := by
          rw [card_eq_sum_ones]
          exact sum_le_sum fun h hh => hhubD2 h (mem_inter.mp hh).1
        rw [W377.sum_card_inter_comm Hin D2] at h1
        have h2 : ∑ w ∈ D2, (T.neighborFinset w ∩ Hin).card ≤ ∑ w ∈ D2, 1 :=
          sum_le_sum hD2le
        rw [sum_const, smul_eq_mul, mul_one] at h2
        omega
      have hHin2 : Hin.card = 2 := by have := hcls.2; omega
      have hRest0 : Rest.card = 0 := by have := hcls.2; omega
      have hk3 : k = 3 := by have := hcls.2; omega
      -- each vertex of `D2` has exactly one neighbour in `Hin`
      have hD2one : ∀ w ∈ D2, (T.neighborFinset w ∩ Hin).card = 1 := by
        apply eq_one_of_card_le_sum D2 _ hD2le
        have h1 : Hin.card ≤ ∑ h ∈ Hin, (T.neighborFinset h ∩ D2).card := by
          rw [card_eq_sum_ones]
          exact sum_le_sum fun h hh => hhubD2 h (mem_inter.mp hh).1
        rw [W377.sum_card_inter_comm Hin D2] at h1
        omega
      have hD3H : D3 = Hin := by
        rw [hD3eq, card_eq_zero.mp hRest0, union_empty]
      -- the out-hub
      obtain ⟨v0, hv0⟩ : (H \ D).Nonempty := by
        rw [← card_pos, card_sdiff]
        have : (D ∩ H) = Hin := by rw [hHin, inter_comm]
        rw [this]; omega
      have hv0H := (mem_sdiff.mp hv0).1
      have hv0D := (mem_sdiff.mp hv0).2
      -- its dominator `w ∈ D2` and the in-hub `v` matched to `w`
      obtain ⟨w, hwD, hv0w⟩ := hD v0
      have hw2 : w ∈ D2 := by
        have := hnbrH v0 hv0H w hv0w; have := hDl w hwD; have := hdeg1 w
        exact mem_filter.mpr ⟨hwD, by omega⟩
      obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (T.neighborFinset w ∩ Hin).card by
        rw [hD2one w hw2]; omega)
      have hwv : T.Adj w v := (mem_neighborFinset _ _ _).mp (mem_inter.mp hv).1
      have hvHin := (mem_inter.mp hv).2
      have hvD : v ∈ D := (mem_inter.mp hvHin).2
      -- `w`'s neighbours are exactly `v0` and `v`
      have hwnbr : ∀ x, T.Adj w x → x = v0 ∨ x = v := by
        intro x hx
        have hdw : T.degree w = 2 := (mem_filter.mp hw2).2
        have hv0v : v0 ≠ v := fun h => hv0D (h ▸ hvD)
        by_contra hne; push Not at hne
        have hsub : ({v0, v, x} : Finset V) ⊆ T.neighborFinset w := by
          intro y hy
          simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact (mem_neighborFinset _ _ _).mpr hv0w.symm
          · exact (mem_neighborFinset _ _ _).mpr hwv
          · exact (mem_neighborFinset _ _ _).mpr hx
        have := card_le_card hsub
        rw [card_neighborFinset_eq_degree, hdw, card_insert_of_notMem (by simp [hv0v, hne.1.symm]),
          card_insert_of_notMem (by simp [hne.2.symm]), card_singleton] at this
        omega
      -- the other in-hub `v'` and its partner `u ∈ D2`
      obtain ⟨v', hv'Hin, hv'v⟩ : ∃ v' ∈ Hin, v' ≠ v := by
        obtain ⟨a, b, hab, hHinab⟩ := card_eq_two.mp hHin2
        by_cases hva : v = a
        · exact ⟨b, by rw [hHinab]; simp, fun h => hab (hva.symm.trans h.symm)⟩
        · exact ⟨a, by rw [hHinab]; simp, fun h => hva h.symm⟩
      have hv'H := (mem_inter.mp hv'Hin).1
      have hv'D := (mem_inter.mp hv'Hin).2
      obtain ⟨u, huD, hv'u⟩ := hD v'
      have hu2 : u ∈ D2 := by
        have := hnbrH v' hv'H u hv'u; have := hDl u huD; have := hdeg1 u
        exact mem_filter.mpr ⟨huD, by omega⟩
      have huw : u ≠ w := by
        rintro rfl
        rcases hwnbr v' hv'u.symm with h | h
        · exact hv0D (h ▸ hv'D)
        · exact hv'v h
      have huv' : T.Adj u v' := hv'u.symm
      -- `D = {w, u, v, v'}`
      have hD2eq : D2 = {w, u} := by
        symm
        apply eq_of_subset_of_card_le
        · intro y hy; simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl <;> assumption
        · rw [h2, card_insert_of_notMem (by simp [huw.symm]), card_singleton]
      have hvv : v ≠ v' := hv'v.symm
      have hHineq : Hin = {v, v'} := by
        symm
        apply eq_of_subset_of_card_le
        · intro y hy; simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl <;> assumption
        · rw [hHin2, card_insert_of_notMem (by simp [hvv]), card_singleton]
      have hDmem : ∀ x ∈ D, x = w ∨ x = u ∨ x = v ∨ x = v' := by
        intro x hx
        rw [← hD23u, hD3H, hD2eq, hHineq] at hx
        simp only [mem_union, mem_insert, mem_singleton] at hx
        tauto
      -- `v0` has exactly one neighbour in `D`, namely `w`, and two further neighbours `a`, `b`
      have hv0one := hDcone v0 (mem_compl.mpr hv0D)
      have hdv0 : T.degree v0 = 3 := (hdegH v0 hv0H).trans hΔ3
      have hnotD : ∀ x, T.Adj v0 x → x ≠ w → x ∉ D := by
        intro x hx hxw hxD
        have hsub : ({w, x} : Finset V) ⊆ T.neighborFinset v0 ∩ D := by
          intro y hy
          simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hv0w, hwD⟩
          · exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hx, hxD⟩
        have := card_le_card hsub
        rw [hv0one, card_insert_of_notMem (by simp [hxw.symm]), card_singleton] at this
        omega
      obtain ⟨a, b, hab, hea⟩ : ∃ a b, a ≠ b ∧ (T.neighborFinset v0).erase w = {a, b} := by
        have : ((T.neighborFinset v0).erase w).card = 2 := by
          rw [card_erase_of_mem ((mem_neighborFinset _ _ _).mpr hv0w),
            card_neighborFinset_eq_degree, hdv0]
        obtain ⟨a, b, hab, h⟩ := card_eq_two.mp this
        exact ⟨a, b, hab, h⟩
      have ha : a ∈ (T.neighborFinset v0).erase w := by rw [hea]; simp
      have hb : b ∈ (T.neighborFinset v0).erase w := by rw [hea]; simp
      have hv0a : T.Adj v0 a := (mem_neighborFinset _ _ _).mp (mem_of_mem_erase ha)
      have hv0b : T.Adj v0 b := (mem_neighborFinset _ _ _).mp (mem_of_mem_erase hb)
      have haD : a ∉ D := hnotD a hv0a (ne_of_mem_erase ha)
      have hbD : b ∉ D := hnotD b hv0b (ne_of_mem_erase hb)
      exact final_config T hT.isAcyclic D hD hv0D hwD hvD hv'D huD hDmem hv0w hwv huv' hwnbr
        hab hv0a hv0b haD hbD
    · have := hcls.2; omega
  · -- `Δ ≥ 4`: the counting bound gives `|I| ≤ 2k`, while `L ≥ 2 + k(Δ-2) ≥ 2k + 2`
    have hcb := W377.counting_bound hT hn D hD hDl
    rw [← hI, hDγ, hγk] at hcb
    -- hubs are internal
    have hHI : H ⊆ I := by
      intro h hh
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [hdegH h hh]; omega
    have hleaf : L.card + k * Δ + 2 * (I.card - k) ≤ 2 * n - 2 := by
      have hsplit : ∑ v, T.degree v =
          ∑ v ∈ L, T.degree v + (∑ v ∈ H, T.degree v + ∑ v ∈ I \ H, T.degree v) := by
        rw [add_comm (∑ v ∈ H, T.degree v), sum_sdiff hHI, ← sum_union]
        · congr 1; ext v; simp only [hL, hI, mem_union, mem_filter, mem_univ, true_and,
            iff_true]; tauto
        · rw [disjoint_filter]; intro v _ h1 h2; exact h2 h1
      have h1 : ∑ v ∈ L, T.degree v = L.card := by
        rw [card_eq_sum_ones]; exact sum_congr rfl fun v hv => (mem_filter.mp hv).2
      have h2 : ∑ h ∈ H, T.degree h = k * Δ := by
        rw [sum_congr rfl hdegH, sum_const, smul_eq_mul]
      have h3 : 2 * (I \ H).card ≤ ∑ v ∈ I \ H, T.degree v := by
        rw [card_eq_sum_ones, mul_sum]
        refine sum_le_sum fun v hv => ?_
        have hvI := (mem_filter.mp (mem_sdiff.mp hv).1).2
        have := hdeg1 v
        omega
      have h4 : (I \ H).card = I.card - k := card_sdiff_of_subset hHI
      omega
    have : k * 4 ≤ k * Δ := Nat.mul_le_mul_left _ hΔ4
    omega

end WrittenOnTheWallII.GraphConjecture377
