import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R2_H3_R2

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R1.H2.R2.H3.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R1.H2.R2.H3.R2
-- Credit: @joffewilliam
-- Take the set of points maximising (number of lines it supports) - tau * (number of points).

open EuclideanGeometry Finset
open scoped Classical Affine

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R2_H3_R2.H1 := by
  intro S A τ hτ hA
  set K : Finset ℝ² → Finset (AffineSubspace ℝ ℝ²) :=
    fun T => A.filter (fun L => ∀ p ∈ S, p ∈ L → p ∈ T) with hK
  obtain ⟨T, hT, hmax⟩ := S.powerset.exists_max_image
    (fun T => ((K T).card : ℝ) - τ * (T.card : ℝ)) ⟨∅, Finset.empty_mem_powerset S⟩
  have hTS : T ⊆ S := Finset.mem_powerset.1 hT
  refine ⟨T, hTS, K T, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · have hKS : K S = A := Finset.filter_true_of_mem fun L _ p hp _ => hp
    have h := hmax S (Finset.mem_powerset_self S)
    simp only [hKS] at h
    have h2 : (0 : ℝ) ≤ τ * (T.card : ℝ) := mul_nonneg hτ.le (Nat.cast_nonneg _)
    linarith
  · intro L hL
    obtain ⟨hLA, hin⟩ := Finset.mem_filter.1 hL
    have h := hA L hLA
    dsimp only [linesWithPointsFor] at h ⊢
    obtain ⟨⟨a, ha, b, hb, hab, hline⟩, hn⟩ := h
    have haL : a ∈ L := by rw [← hline]; exact left_mem_affineSpan_pair ℝ a b
    have hbL : b ∈ L := by rw [← hline]; exact right_mem_affineSpan_pair ℝ a b
    refine ⟨⟨a, hin a ha haL, b, hin b hb hbL, hab, hline⟩, ?_⟩
    have e : ((L : Set ℝ²) ∩ (T : Set ℝ²)) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext r
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, hTS h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, hin r h2 h1⟩
    rw [e]
    exact hn
  · intro p hp
    by_contra hlt
    rw [not_le] at hlt
    have hsub : (K T).filter (fun L => p ∉ L) ⊆ K (T.erase p) := by
      intro L hL
      obtain ⟨hLK, hpL⟩ := Finset.mem_filter.1 hL
      obtain ⟨hLA, hin⟩ := Finset.mem_filter.1 hLK
      refine Finset.mem_filter.2 ⟨hLA, fun r hr hrL => Finset.mem_erase.2 ⟨?_, hin r hr hrL⟩⟩
      rintro rfl
      exact hpL hrL
    have hsplit : ((K T).filter (fun L => p ∈ L)).card + ((K T).filter (fun L => p ∉ L)).card
        = (K T).card := Finset.card_filter_add_card_filter_not _
    have hsplitR : (((K T).filter (fun L => p ∈ L)).card : ℝ)
        + (((K T).filter (fun L => p ∉ L)).card : ℝ) = ((K T).card : ℝ) := by
      exact_mod_cast hsplit
    have h1 : (((K T).filter (fun L => p ∉ L)).card : ℝ) ≤ ((K (T.erase p)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have h2 : ((T.erase p).card : ℝ) + 1 = (T.card : ℝ) := by
      exact_mod_cast Finset.card_erase_add_one hp
    have h3 := hmax (T.erase p)
      (Finset.mem_powerset.2 ((Finset.erase_subset _ _).trans hTS))
    have h4: τ * ((T.erase p).card : ℝ) = τ * (T.card : ℝ) - τ := by
      rw [← h2]; ring
    linarith
