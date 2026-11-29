import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1

/-!
# Proof of Step H1 (`16 * A'.card ≤ S.card ^ 2`)

Sharp four-partite Turan cap for rainbow families of four-point lines in `ℝ²`.
Credit: @joffewilliam
-/

open EuclideanGeometry
open scoped Classical

private lemma line_eq_of_mem_linesWithPointsFor_H1 {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 S) {a b : ℝ²} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    line[ℝ, a, b] = L := by
  obtain ⟨⟨p, _, q, _, hpq, rfl⟩, _⟩ := hL
  have hfinL : Module.finrank ℝ (line[ℝ, p, q]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq)
  have hfinab : Module.finrank ℝ (line[ℝ, a, b]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hab)
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ a b) ha).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem ha hb)
  · exact hfinab.trans hfinL.symm

private lemma card_le_mul_of_disjoint_rainbow {S U V : Finset ℝ²} (hUV : Disjoint U V)
    {A' : Finset (AffineSubspace ℝ ℝ²)}
    (hA' : ∀ L ∈ A', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (U.filter (fun p => p ∈ L)).card = 1 ∧ (V.filter (fun p => p ∈ L)).card = 1) :
    A'.card ≤ U.card * V.card := by
  let f : {L // L ∈ A'} → ℝ² × ℝ² := fun L =>
    let hu : ∃ p, p ∈ U.filter (fun p => p ∈ L.1) := Finset.card_pos.mp (by rw [(hA' L.1 L.2).2.1]; decide)
    let hv : ∃ p, p ∈ V.filter (fun p => p ∈ L.1) := Finset.card_pos.mp (by rw [(hA' L.1 L.2).2.2]; decide)
    (Classical.choose hu, Classical.choose hv)
  have hf_mem : ∀ L : {L // L ∈ A'}, (f L).1 ∈ U ∧ (f L).1 ∈ L.1 ∧ (f L).2 ∈ V ∧ (f L).2 ∈ L.1 := by
    intro L
    let hu : ∃ p, p ∈ U.filter (fun p => p ∈ L.1) := Finset.card_pos.mp (by rw [(hA' L.1 L.2).2.1]; decide)
    let hv : ∃ p, p ∈ V.filter (fun p => p ∈ L.1) := Finset.card_pos.mp (by rw [(hA' L.1 L.2).2.2]; decide)
    have h1 := Finset.mem_filter.mp (Classical.choose_spec hu)
    have h2 := Finset.mem_filter.mp (Classical.choose_spec hv)
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  have hf_inj : Function.Injective f := by
    intro L1 L2 hEq
    obtain ⟨hu1, hu1L1, hv1, hv1L1⟩ := hf_mem L1
    obtain ⟨_, hu2L2, _, hv2L2⟩ := hf_mem L2
    have h1 : (f L1).1 = (f L2).1 := congrArg Prod.fst hEq
    have h2 : (f L1).2 = (f L2).2 := congrArg Prod.snd hEq
    rw [← h1] at hu2L2
    rw [← h2] at hv2L2
    have hne : (f L1).1 ≠ (f L1).2 := fun he => Finset.disjoint_left.mp hUV hu1 (he ▸ hv1)
    apply Subtype.ext
    rw [← line_eq_of_mem_linesWithPointsFor_H1 (hA' L1.1 L1.2).1 hu1L1 hv1L1 hne,
        ← line_eq_of_mem_linesWithPointsFor_H1 (hA' L2.1 L2.2).1 hu2L2 hv2L2 hne]
  have hsub : A'.attach.image f ⊆ U ×ˢ V := by
    intro p hp
    obtain ⟨L, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hu, _, hv, _⟩ := hf_mem L
    exact Finset.mem_product.mpr ⟨hu, hv⟩
  calc
    A'.card = A'.attach.card := (Finset.card_attach).symm
    _ = (A'.attach.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ (U ×ˢ V).card := Finset.card_le_card hsub
    _ = U.card * V.card := Finset.card_product U V

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1.H1 := by
  intro S W0 W1 W2 W3 hW0 hW1 hW2 hW3 h01 h02 h03 h12 h13 h23 A' hA'
  have h01' : A'.card ≤ W0.card * W1.card :=
    card_le_mul_of_disjoint_rainbow h01 (fun L hL => ⟨(hA' L hL).1, (hA' L hL).2.1, (hA' L hL).2.2.1⟩)
  have h23' : A'.card ≤ W2.card * W3.card :=
    card_le_mul_of_disjoint_rainbow h23 (fun L hL => ⟨(hA' L hL).1, (hA' L hL).2.2.2.1, (hA' L hL).2.2.2.2⟩)
  have hd01_2 : Disjoint (W0 ∪ W1) W2 := Finset.disjoint_union_left.mpr ⟨h02, h12⟩
  have hd012_3 : Disjoint (W0 ∪ W1 ∪ W2) W3 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨h03, h13⟩, h23⟩
  have hsum : W0.card + W1.card + W2.card + W3.card ≤ S.card := by
    have hsub : W0 ∪ W1 ∪ W2 ∪ W3 ⊆ S :=
      Finset.union_subset (Finset.union_subset (Finset.union_subset hW0 hW1) hW2) hW3
    have hcard : (W0 ∪ W1 ∪ W2 ∪ W3).card = W0.card + W1.card + W2.card + W3.card := by
      rw [Finset.card_union_of_disjoint hd012_3, Finset.card_union_of_disjoint hd01_2,
          Finset.card_union_of_disjoint h01]
    rw [← hcard]
    exact Finset.card_le_card hsub
  have h4mul : ∀ a b : ℕ, 4 * (a * b) ≤ (a + b) ^ 2 := by
    intro a b
    zify
    nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
  rcases (show 2 * (W0.card + W1.card) ≤ S.card ∨ 2 * (W2.card + W3.card) ≤ S.card by omega) with h | h
  · calc
      16 * A'.card ≤ 16 * (W0.card * W1.card) := Nat.mul_le_mul_left 16 h01'
      _ = 4 * (4 * (W0.card * W1.card)) := by ring
      _ ≤ 4 * (W0.card + W1.card) ^ 2 := Nat.mul_le_mul_left 4 (h4mul _ _)
      _ = (2 * (W0.card + W1.card)) ^ 2 := by ring
      _ ≤ S.card ^ 2 := Nat.pow_le_pow_left h 2
  · calc
      16 * A'.card ≤ 16 * (W2.card * W3.card) := Nat.mul_le_mul_left 16 h23'
      _ = 4 * (4 * (W2.card * W3.card)) := by ring
      _ ≤ 4 * (W2.card + W3.card) ^ 2 := Nat.mul_le_mul_left 4 (h4mul _ _)
      _ = (2 * (W2.card + W3.card)) ^ 2 := by ring
      _ ≤ S.card ^ 2 := Nat.pow_le_pow_left h 2
