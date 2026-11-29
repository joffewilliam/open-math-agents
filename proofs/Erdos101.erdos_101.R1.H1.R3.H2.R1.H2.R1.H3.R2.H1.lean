import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1_H3_R2

-- Step Erdos101.erdos_101.R1.H1.R3.H2.R1.H2.R1.H3.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R3.H2.R1.H2.R1.H3.R2
-- Credit: @joffewilliam

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1_H3_R2.H1 := by
  intro W f h
  exact Finset.card_le_mul_card_image W 3 h
