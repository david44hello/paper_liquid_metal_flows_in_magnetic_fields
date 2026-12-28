-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LiquidMetalMHD

/-!
Elaborated type checks and kernel axiom printouts for all compared statements of the paper
(version 1). Every declaration must depend solely on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

#check @LiquidMetalMHD.Paper.lemma_2_1
#print axioms LiquidMetalMHD.Paper.lemma_2_1
#check @LiquidMetalMHD.Paper.lemma_2_1_convex
#print axioms LiquidMetalMHD.Paper.lemma_2_1_convex
#check @LiquidMetalMHD.Paper.theorem_1_a_i
#print axioms LiquidMetalMHD.Paper.theorem_1_a_i
#check @LiquidMetalMHD.Paper.theorem_1_a_ii_escape_and_insulating
#print axioms LiquidMetalMHD.Paper.theorem_1_a_ii_escape_and_insulating
#check @LiquidMetalMHD.Paper.theorem_1_a_ii_conducting_restoration
#print axioms LiquidMetalMHD.Paper.theorem_1_a_ii_conducting_restoration
#check @LiquidMetalMHD.Paper.theorem_1_a_iii
#print axioms LiquidMetalMHD.Paper.theorem_1_a_iii
#check @LiquidMetalMHD.Paper.theorem_1_a_iv
#print axioms LiquidMetalMHD.Paper.theorem_1_a_iv
#check @LiquidMetalMHD.Paper.theorem_1_b_i
#print axioms LiquidMetalMHD.Paper.theorem_1_b_i
#check @LiquidMetalMHD.Paper.theorem_1_b_i_green_comparison
#print axioms LiquidMetalMHD.Paper.theorem_1_b_i_green_comparison
#check @LiquidMetalMHD.Paper.theorem_1_b_ii
#print axioms LiquidMetalMHD.Paper.theorem_1_b_ii
#check @LiquidMetalMHD.Paper.theorem_1_b_ii_modal
#print axioms LiquidMetalMHD.Paper.theorem_1_b_ii_modal
#check @LiquidMetalMHD.Paper.theorem_1_c
#print axioms LiquidMetalMHD.Paper.theorem_1_c
#check @LiquidMetalMHD.Paper.theorem_2_a
#print axioms LiquidMetalMHD.Paper.theorem_2_a
#check @LiquidMetalMHD.Paper.theorem_2_b
#print axioms LiquidMetalMHD.Paper.theorem_2_b
#check @LiquidMetalMHD.Paper.theorem_2_c_i
#print axioms LiquidMetalMHD.Paper.theorem_2_c_i
#check @LiquidMetalMHD.Paper.theorem_2_c_ii
#print axioms LiquidMetalMHD.Paper.theorem_2_c_ii
#check @LiquidMetalMHD.Paper.theorem_2_d_i
#print axioms LiquidMetalMHD.Paper.theorem_2_d_i
#check @LiquidMetalMHD.Paper.theorem_2_d_ii
#print axioms LiquidMetalMHD.Paper.theorem_2_d_ii
#check @LiquidMetalMHD.Paper.theorem_2_d_ii_explicit_strip
#print axioms LiquidMetalMHD.Paper.theorem_2_d_ii_explicit_strip
#check @LiquidMetalMHD.Paper.theorem_2_d_iii
#print axioms LiquidMetalMHD.Paper.theorem_2_d_iii
#check @LiquidMetalMHD.Paper.theorem_3
#print axioms LiquidMetalMHD.Paper.theorem_3
#check @LiquidMetalMHD.Paper.theorem_4_a
#print axioms LiquidMetalMHD.Paper.theorem_4_a
#check @LiquidMetalMHD.Paper.theorem_4_a_sharpness
#print axioms LiquidMetalMHD.Paper.theorem_4_a_sharpness
#check @LiquidMetalMHD.Paper.theorem_4_b
#print axioms LiquidMetalMHD.Paper.theorem_4_b
#check @LiquidMetalMHD.Paper.theorem_5_a_translation
#print axioms LiquidMetalMHD.Paper.theorem_5_a_translation
#check @LiquidMetalMHD.Paper.theorem_5_a_rotation
#print axioms LiquidMetalMHD.Paper.theorem_5_a_rotation
#check @LiquidMetalMHD.Paper.theorem_5_b_i
#print axioms LiquidMetalMHD.Paper.theorem_5_b_i
#check @LiquidMetalMHD.Paper.theorem_5_b_ii
#print axioms LiquidMetalMHD.Paper.theorem_5_b_ii
#check @LiquidMetalMHD.Paper.theorem_5_c
#print axioms LiquidMetalMHD.Paper.theorem_5_c
#check @LiquidMetalMHD.Paper.theorem_5_d_i
#print axioms LiquidMetalMHD.Paper.theorem_5_d_i
#check @LiquidMetalMHD.Paper.theorem_5_d_ii
#print axioms LiquidMetalMHD.Paper.theorem_5_d_ii
#check @LiquidMetalMHD.Paper.theorem_5_d_ii_divergence
#print axioms LiquidMetalMHD.Paper.theorem_5_d_ii_divergence
