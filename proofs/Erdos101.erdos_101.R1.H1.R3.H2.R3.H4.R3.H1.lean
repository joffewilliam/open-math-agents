import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R3

-- Step Erdos101.erdos_101.R1.H1.R3.H2.R3.H4.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R3.H2.R3.H4.R3
-- Credit: @joffewilliam
-- A line with two points sharing a coordinate is the axis-parallel line through any of its
-- points, so at most one such line of each direction passes through p.

open EuclideanGeometry
open scoped Classical Affine

namespace OMA.ScoutAxisStar

lemma eq_line {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L)
    (hpq : p ≠ q) : L = line[ℝ, p, q] := by
  dsimp only [linesWithPointsFor] at hL
  obtain ⟨⟨a, _, b, _, _, hab⟩, _⟩ := hL
  refine hab.symm.trans (Eq.symm ?_)
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne (by rw [hab]; exact hp) (by rw [hab]; exact hq) hpq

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

end OMA.ScoutAxisStar

open OMA.ScoutAxisStar in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R3.H1 := by
  intro S p A hA
  set bad : Fin 2 → Finset (AffineSubspace ℝ ℝ²) := fun k =>
    A.filter (fun L => ∃ a ∈ S, ∃ b ∈ S, a ∈ L ∧ b ∈ L ∧ a ≠ b ∧ a k = b k) with hbad
  have hone : ∀ k j : Fin 2, k ≠ j → (∀ i : Fin 2, i = k ∨ i = j) → (bad k).card ≤ 1 := by
    intro k j hkj two
    have key : ∀ L ∈ bad k, L = line[ℝ, p, p + EuclideanSpace.single j (1 : ℝ)] := by
      intro L hL
      obtain ⟨hLA, a, _, b, _, haL, hbL, hab, hk⟩ := Finset.mem_filter.1 hL
      obtain ⟨hpL, h4⟩ := hA L hLA
      refine eq_line h4 hpL (axis_mem k j hkj two haL hbL hpL hab hk) ?_
      intro h
      have := congrArg (fun v : ℝ² => v j) h
      simp [PiLp.single_apply] at this
    refine Finset.card_le_one.2 fun L hL M hM => ?_
    rw [key L hL, key M hM]
  have h0 : (bad 0).card ≤ 1 := hone 0 1 (by decide) (by decide)
  have h1 : (bad 1).card ≤ 1 := hone 1 0 (by decide) (by decide)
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
