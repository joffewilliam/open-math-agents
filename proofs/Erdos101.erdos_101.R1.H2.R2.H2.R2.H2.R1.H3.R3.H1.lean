import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R3

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R3
-- Credit: @joffewilliam
-- Each four-point line owns twelve ordered pairs of distinct points, and no pair is owned twice.

open EuclideanGeometry Finset
open scoped Classical Affine

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R3.H1 := by
  intro S D hD
  set T : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) :=
    fun L => (S.filter (fun r => r ∈ L)).offDiag with hT
  have eq_line : ∀ L ∈ D, ∀ p q : ℝ², p ∈ L → q ∈ L → p ≠ q → line[ℝ, p, q] = L := by
    intro L hL p q hp hq hpq
    have h := hD L hL
    dsimp only [linesWithPointsFor] at h
    obtain ⟨⟨a, _, b, _, _, hab⟩, _⟩ := h
    refine Eq.trans ?_ hab
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne (by rw [hab]; exact hp)
      (by rw [hab]; exact hq) hpq
  have h12 : ∀ L ∈ D, (T L).card = 12 := by
    intro L hL
    have h := hD L hL
    dsimp only [linesWithPointsFor] at h
    have e : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter fun r => r ∈ L : Finset ℝ²) : Set ℝ²) := by
      ext r
      simp [and_comm]
    have hn := h.2
    rw [e, Set.ncard_coe_finset] at hn
    simp only [hT]
    rw [Finset.offDiag_card, hn]
  have hdisj : (D : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint T := by
    intro L₁ h1 L₂ h2 hne
    show Disjoint (T L₁) (T L₂)
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    apply hne
    obtain ⟨a1, b1, c1⟩ := Finset.mem_offDiag.1 hz1
    obtain ⟨a2, b2, _⟩ := Finset.mem_offDiag.1 hz2
    exact (eq_line L₁ (Finset.mem_coe.1 h1) z.1 z.2 (Finset.mem_filter.1 a1).2
        (Finset.mem_filter.1 b1).2 c1).symm.trans
      (eq_line L₂ (Finset.mem_coe.1 h2) z.1 z.2 (Finset.mem_filter.1 a2).2
        (Finset.mem_filter.1 b2).2 c1)
  have hsub : D.biUnion T ⊆ S.offDiag := by
    intro z hz
    obtain ⟨L, _, hz⟩ := Finset.mem_biUnion.1 hz
    obtain ⟨a, b, c⟩ := Finset.mem_offDiag.1 hz
    exact Finset.mem_offDiag.2 ⟨(Finset.mem_filter.1 a).1, (Finset.mem_filter.1 b).1, c⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl h12, Finset.sum_const, smul_eq_mul,
    Finset.offDiag_card] at h
  rw [Nat.mul_sub_one, Nat.mul_comm]
  exact h
