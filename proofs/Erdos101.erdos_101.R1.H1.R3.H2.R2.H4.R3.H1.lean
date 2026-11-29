import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R3

-- Step Erdos101.erdos_101.R1.H1.R3.H2.R2.H4.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R3.H2.R2.H4.R3
-- Credit: @joffewilliam
-- Two different axis-parallel lines of the same direction share no point, so their four-point
-- sets are disjoint: there are at most |S| / 4 such lines in each direction.

open EuclideanGeometry
open scoped Classical Affine

namespace OMA.ScoutAxisCount

lemma eq_line {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L)
    (hpq : p ≠ q) : L = line[ℝ, p, q] := by
  dsimp only [linesWithPointsFor] at hL
  obtain ⟨⟨a, _, b, _, _, hab⟩, _⟩ := hL
  refine hab.symm.trans (Eq.symm ?_)
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne (by rw [hab]; exact hp) (by rw [hab]; exact hq) hpq

lemma four_pts {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter fun p => p ∈ L).card = 4 := by
  dsimp only [linesWithPointsFor] at hL
  have e : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter fun p => p ∈ L : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp [and_comm]
  have h := hL.2
  rwa [e, Set.ncard_coe_finset] at h

/-- If two distinct points of a line share coordinate `k`, the line moves freely in the other
coordinate. -/
lemma axis_mem {L : AffineSubspace ℝ ℝ²} {a b s : ℝ²} (k j : Fin 2) (hkj : k ≠ j)
    (two : ∀ i : Fin 2, i = k ∨ i = j) (ha : a ∈ L) (hb : b ∈ L) (hs : s ∈ L) (hab : a ≠ b)
    (hk : a k = b k) : s + EuclideanSpace.single j (1 : ℝ) ∈ L := by
  have hj : b j - a j ≠ 0 := by
    intro h
    apply hab
    ext i
    rcases two i with hi | hi <;> rw [hi]
    · exact hk
    · linarith
  have e : (b j - a j)⁻¹ • (b -ᵥ a) +ᵥ s = s + EuclideanSpace.single j (1 : ℝ) := by
    ext i
    simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, PiLp.single_apply]
    rcases two i with hi | hi <;> rw [hi]
    · rw [if_neg hkj, hk]
      ring
    · rw [if_pos rfl, inv_mul_cancel₀ hj, add_comm]
  rw [← e]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (L.direction.smul_mem _ (L.vsub_mem_direction hb ha)) hs

end OMA.ScoutAxisCount

open OMA.ScoutAxisCount in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R3.H1 := by
  intro S A hA
  set bad : Fin 2 → Finset (AffineSubspace ℝ ℝ²) := fun k =>
    A.filter (fun L => ∃ a ∈ S, ∃ b ∈ S, a ∈ L ∧ b ∈ L ∧ a ≠ b ∧ a k = b k) with hbad
  have hcount : ∀ k j : Fin 2, k ≠ j → (∀ i : Fin 2, i = k ∨ i = j) →
      4 * (bad k).card ≤ S.card := by
    intro k j hkj two
    have key : ∀ L ∈ bad k, ∀ s ∈ L, L = line[ℝ, s, s + EuclideanSpace.single j (1 : ℝ)] := by
      intro L hL s hs
      obtain ⟨hLA, a, _, b, _, haL, hbL, hab, hk⟩ := Finset.mem_filter.1 hL
      refine eq_line (hA L hLA) hs (axis_mem k j hkj two haL hbL hs hab hk) ?_
      intro h
      have := congrArg (fun v : ℝ² => v j) h
      simp [PiLp.single_apply] at this
    have hdisj : (bad k : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
        (fun L => S.filter fun p => p ∈ L) := by
      intro L hL M hM hne
      refine Finset.disjoint_left.2 fun s hsL hsM => hne ?_
      rw [key L hL s (Finset.mem_filter.1 hsL).2, key M hM s (Finset.mem_filter.1 hsM).2]
    have h4 : ∀ L ∈ bad k, (S.filter fun p => p ∈ L).card = 4 :=
      fun L hL => four_pts (hA L (Finset.mem_filter.1 hL).1)
    have hsub : (bad k).biUnion (fun L => S.filter fun p => p ∈ L) ⊆ S :=
      Finset.biUnion_subset.2 fun L _ => Finset.filter_subset _ _
    have h := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul] at h
    omega
  have h0 : 4 * (bad 0).card ≤ S.card := hcount 0 1 (by decide) (by decide)
  have h1 : 4 * (bad 1).card ≤ S.card := hcount 1 0 (by decide) (by decide)
  refine ⟨A \ (bad 0 ∪ bad 1), Finset.sdiff_subset, ?_, ?_⟩
  · have hsub : A ⊆ (A \ (bad 0 ∪ bad 1)) ∪ (bad 0 ∪ bad 1) := by
      intro L hL
      by_cases h : L ∈ bad 0 ∪ bad 1
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hL, h⟩)
    have c1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have c2 := Finset.card_union_le (bad 0) (bad 1)
    omega
  · intro L hL a ha b hb haL hbL hab
    obtain ⟨hLA, hn⟩ := Finset.mem_sdiff.1 hL
    constructor
    · intro h
      exact hn (Finset.mem_union_left _
        (Finset.mem_filter.2 ⟨hLA, a, ha, b, hb, haL, hbL, hab, h⟩))
    · intro h
      exact hn (Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨hLA, a, ha, b, hb, haL, hbL, hab, h⟩))
