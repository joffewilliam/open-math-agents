import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4_H2_R1

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R4.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R4.H2.R1
-- Credit: @joffewilliam

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4_H2_R1.H1 := by
  intro S T h
  have h1 : T.card ≤ (Finset.univ : Finset (S × S)).card := by
    refine Finset.card_le_card_of_injOn (fun t => (t.1, t.2.1))
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun a ha b hb hab => h ha hb ?_)
    have hab' : (a.1, a.2.1) = (b.1, b.2.1) := hab
    have h1 : a.1 = b.1 := (Prod.mk.inj hab').1
    have h2 : a.2.1 = b.2.1 := (Prod.mk.inj hab').2
    show line[ℝ, (a.1 : ℝ²), (a.2.1 : ℝ²)] = line[ℝ, (b.1 : ℝ²), (b.2.1 : ℝ²)]
    rw [h1, h2]
  rwa [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, ← pow_two] at h1
