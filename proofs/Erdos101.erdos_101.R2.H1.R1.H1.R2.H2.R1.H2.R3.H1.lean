import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R3

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R1.H2.R3
-- Credit: @joffewilliam
-- Triples whose first two points share the second coordinate span horizontal lines; distinct
-- triples span distinct lines, so there is at most one per height, hence at most |S| of them.

open EuclideanGeometry
open scoped Classical Affine

namespace OMA.ScoutLevelTriples

/-- A point at the height of a horizontal line lies on it. -/
lemma mem_level {a b q : ℝ²} (h0 : a 0 ≠ b 0) (hab : a 1 = b 1) (hq : q 1 = a 1) :
    q ∈ line[ℝ, a, b] := by
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hd : b 0 - a 0 ≠ 0 := sub_ne_zero.2 (Ne.symm h0)
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨(q 0 - a 0) / (b 0 - a 0), ?_⟩
  rw [AffineMap.lineMap_apply]
  ext i
  simp only [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul]
  rcases two i with hi | hi <;> rw [hi]
  · rw [div_mul_cancel₀ _ hd]
    ring
  · rw [← hab, hq]
    ring

lemma level_le {a b c d : ℝ²} (hab0 : a 0 ≠ b 0) (hab : a 1 = b 1) (hcd : c 1 = d 1)
    (hac : c 1 = a 1) : line[ℝ, c, d] ≤ line[ℝ, a, b] :=
  affineSpan_pair_le_of_mem_of_mem (mem_level hab0 hab hac)
    (mem_level hab0 hab (hcd.symm.trans hac))

end OMA.ScoutLevelTriples

open OMA.ScoutLevelTriples in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R3.H1 := by
  intro ρ hρ
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / ρ)
  refine ⟨N, fun S hS T hT hinj hx => ?_⟩
  set bad := T.filter (fun e => (e.1 : ℝ²) 1 = (e.2.1 : ℝ²) 1) with hbad
  have hcount : bad.card ≤ S.card := by
    have h : bad.card ≤ (S.image fun p : ℝ² => p 1).card := by
      refine Finset.card_le_card_of_injOn (fun e => (e.1 : ℝ²) 1)
        (fun e _ => Finset.mem_image.2 ⟨(e.1 : ℝ²), e.1.2, rfl⟩) ?_
      intro e he f hf hef
      obtain ⟨heT, hel⟩ := Finset.mem_filter.1 he
      obtain ⟨hfT, hfl⟩ := Finset.mem_filter.1 hf
      refine hinj heT hfT ?_
      have h1 : (e.1 : ℝ²) 1 = (f.1 : ℝ²) 1 := hef
      exact le_antisymm (level_le (hx f hfT) hfl hel h1) (level_le (hx e heT) hel hfl h1.symm)
    exact h.trans Finset.card_image_le
  refine ⟨T \ bad, Finset.sdiff_subset, ?_, ?_⟩
  · have hsplit : (T \ bad).card + bad.card = T.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hsplit' : ((T \ bad).card : ℝ) + (bad.card : ℝ) = (T.card : ℝ) := by
      exact_mod_cast hsplit
    have hb : (bad.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcount
    have hSN : (N : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS
    have h1 : 2 ≤ ρ * (S.card : ℝ) := by
      have h := (hN.trans hSN)
      rw [div_le_iff₀ hρ] at h
      linarith
    have h2 : 2 * (S.card : ℝ) ≤ ρ * (S.card : ℝ) ^ 2 := by
      have h := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) S.card)
      nlinarith
    linarith
  · intro e he h
    obtain ⟨heT, hn⟩ := Finset.mem_sdiff.1 he
    exact hn (Finset.mem_filter.2 ⟨heT, h⟩)
