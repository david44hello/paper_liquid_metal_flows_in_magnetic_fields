-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LiquidMetalMHD

/-!
Elaborated type checks and kernel axiom printouts for all 46 compared statements of the paper
(version 1, v2 release). Every declaration must depend solely on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

#check @LiquidMetalMHD.Paper.poincare_1d_dirichlet
#print axioms LiquidMetalMHD.Paper.poincare_1d_dirichlet
#check @LiquidMetalMHD.Paper.bessel_j0_first_zero
#print axioms LiquidMetalMHD.Paper.bessel_j0_first_zero
#check @LiquidMetalMHD.Paper.lemma_2_1
#print axioms LiquidMetalMHD.Paper.lemma_2_1
#check @LiquidMetalMHD.Paper.lemma_2_1_convex
#print axioms LiquidMetalMHD.Paper.lemma_2_1_convex
#check @LiquidMetalMHD.Paper.theorem_1_a_i
#print axioms LiquidMetalMHD.Paper.theorem_1_a_i
#check @LiquidMetalMHD.Paper.theorem_1_a_i_integrated
#print axioms LiquidMetalMHD.Paper.theorem_1_a_i_integrated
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
#check @LiquidMetalMHD.Paper.theorem_1_b_i_strict_green_comparison
#print axioms LiquidMetalMHD.Paper.theorem_1_b_i_strict_green_comparison
#check @LiquidMetalMHD.Paper.remark_1_1_crossover
#print axioms LiquidMetalMHD.Paper.remark_1_1_crossover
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
#check @LiquidMetalMHD.Paper.theorem_2_b_primal_dual
#print axioms LiquidMetalMHD.Paper.theorem_2_b_primal_dual
#check @LiquidMetalMHD.Paper.theorem_2_c_i
#print axioms LiquidMetalMHD.Paper.theorem_2_c_i
#check @LiquidMetalMHD.Paper.theorem_2_c_i_high_Ha
#print axioms LiquidMetalMHD.Paper.theorem_2_c_i_high_Ha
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
#check @LiquidMetalMHD.Paper.theorem_3_crossing_and_Kmin
#print axioms LiquidMetalMHD.Paper.theorem_3_crossing_and_Kmin
#check @LiquidMetalMHD.Paper.theorem_3_item_ii_large_Ha
#print axioms LiquidMetalMHD.Paper.theorem_3_item_ii_large_Ha
#check @LiquidMetalMHD.Paper.theorem_3_item_iii_high_Re_plateau
#print axioms LiquidMetalMHD.Paper.theorem_3_item_iii_high_Re_plateau
#check @LiquidMetalMHD.Paper.theorem_4_a
#print axioms LiquidMetalMHD.Paper.theorem_4_a
#check @LiquidMetalMHD.Paper.theorem_4_a_C1
#print axioms LiquidMetalMHD.Paper.theorem_4_a_C1
#check @LiquidMetalMHD.Paper.theorem_4_a_sharpness
#print axioms LiquidMetalMHD.Paper.theorem_4_a_sharpness
#check @LiquidMetalMHD.Paper.theorem_4_b
#print axioms LiquidMetalMHD.Paper.theorem_4_b
#check @LiquidMetalMHD.Paper.theorem_5_a_translation
#print axioms LiquidMetalMHD.Paper.theorem_5_a_translation
#check @LiquidMetalMHD.Paper.theorem_5_a_translation_primal_dual
#print axioms LiquidMetalMHD.Paper.theorem_5_a_translation_primal_dual
#check @LiquidMetalMHD.Paper.theorem_5_a_rotation
#print axioms LiquidMetalMHD.Paper.theorem_5_a_rotation
#check @LiquidMetalMHD.Paper.theorem_5_a_rotation_conductivity
#print axioms LiquidMetalMHD.Paper.theorem_5_a_rotation_conductivity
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
#check @LiquidMetalMHD.Paper.theorem_5_d_ii_divergence_thomson
#print axioms LiquidMetalMHD.Paper.theorem_5_d_ii_divergence_thomson
