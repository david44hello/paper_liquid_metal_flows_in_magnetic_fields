-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LiquidMetalMHD.Defs

/-!
# LiquidMetalMHD.Witnesses — Concrete Non-Vacuous Witnesses for All Trust-Surface Structures

Every structure in `LiquidMetalMHD.Defs` is inhabited below by a concrete, non-degenerate
example (strictly positive field, dissipation, velocity/mode energy, and supercritical
parameters where applicable), certifying that all hypotheses are mutually consistent and
non-vacuous.
-/

@[expose] public section

noncomputable section

namespace LiquidMetalMHD.Witnesses

open scoped RealInnerProductSpace

private lemma tsum_unit {f : Unit → ℝ} : ∑' i : Unit, f i = f () := by
  rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]

/-- Non-degenerate concrete `PrimalDualSystem` on `ℝ → ℝ²` with nonzero gradient map
`G(η) = (η, 0)` and strictly positive passive wall form `B_wall(η₁, η₂) = η₁ η₂`. -/
def concretePrimalDualSystem : PrimalDualSystem ℝ (EuclideanSpace ℝ (Fin 2)) where
  G :=
    { toLinearMap :=
        { toFun := fun x => WithLp.toLp 2 ![x, 0]
          map_add' := fun x y => by ext i; fin_cases i <;> simp
          map_smul' := fun r x => by ext i; fin_cases i <;> simp }
      cont := by
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
          (continuous_pi fun i => by fin_cases i <;> [exact continuous_id; exact continuous_const]) }
  B_wall := ContinuousLinearMap.mul ℝ ℝ
  hB_symm := fun x y => mul_comm x y
  hB_nonneg := fun x => mul_self_nonneg x
  c_coerc := 1
  hc_pos := zero_lt_one
  hcoerc := fun x => by
    simp only [one_mul, ContinuousLinearMap.mul_apply']
    have hnorm : ‖x‖ ^ 2 = x * x := by rw [Real.norm_eq_abs, sq_abs, sq]
    rw [hnorm]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem concretePrimalDualSystem_nondegenerate :
    concretePrimalDualSystem.W_wall (1 : ℝ) = 1 ∧
    ‖concretePrimalDualSystem.G (1 : ℝ)‖ ^ 2 = 1 := by
  constructor
  · simp [concretePrimalDualSystem, PrimalDualSystem.W_wall]
  · simp [concretePrimalDualSystem, EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- Non-degenerate concrete `RBMCModalBalance` witness (supercritical `Nu = 2 > 1`, `Q = 10`,
`θ = 0`, single nonzero horizontal mode `k = π` with `W2 = 4 π²`, `T2 = 1 / (4 π²)`,
`meanGradSq = 1 / 2`). -/
def concreteRBMCModalBalance : RBMCModalBalance Unit where
  Ra := 100000
  Q := 10
  θ := 0
  Nu := 2
  hRa := by norm_num
  hQ := by norm_num
  hθ := ⟨le_rfl, by positivity⟩
  k := fun _ => Real.pi
  hk := fun _ => Real.pi_pos
  W2 := fun _ => 4 * Real.pi ^ 2
  hW2 := fun _ => by positivity
  T2 := fun _ => 1 / (4 * Real.pi ^ 2)
  hT2 := fun _ => by positivity
  meanGradSq := 1 / 2
  hmeanGradSq := by norm_num
  hSumW := hasSum_fintype _ |>.summable
  hSumT := hasSum_fintype _ |>.summable
  hSumWT := hasSum_fintype _ |>.summable
  hKE := by
    rw [tsum_unit]
    simp only [Q_eff, Real.cos_zero, one_pow, mul_one]
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hpi0 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    have hEq : ((Real.pi ^ 2 + Real.pi ^ 2) ^ 2 + Real.pi ^ 2 * 10) / Real.pi ^ 2 *
        (4 * Real.pi ^ 2) = 16 * Real.pi ^ 4 + 40 * Real.pi ^ 2 := by
      field_simp; ring
    rw [hEq]
    have hpi2 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos]
    nlinarith [Real.pi_pos]
  hTh := by
    rw [tsum_unit]
    have hpi0 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    have : (Real.pi ^ 2 + Real.pi ^ 2) * (1 / (4 * Real.pi ^ 2)) = 1 / 2 := by
      field_simp; ring
    linarith
  hFlux := by
    rw [tsum_unit]
    have h1 : Real.sqrt (4 * Real.pi ^ 2) = 2 * Real.pi := by
      rw [show 4 * Real.pi ^ 2 = (2 * Real.pi) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have h2 : Real.sqrt (1 / (4 * Real.pi ^ 2)) = 1 / (2 * Real.pi) := by
      rw [show 1 / (4 * Real.pi ^ 2) = (1 / (2 * Real.pi)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [h1, h2]
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    have : 2 * Real.pi * (1 / (2 * Real.pi)) = 1 := by field_simp
    linarith
  hMeanBL := fun δ hδ => by
    have hδ0 : 0 < δ := hδ.1
    have hδhalf : δ ≤ 1 / 2 := hδ.2
    have hsq : δ ^ 2 ≤ δ * (1 / 2) := by nlinarith
    have hsqrt : δ ≤ Real.sqrt δ * Real.sqrt (1 / 2 : ℝ) := by
      rw [← Real.sqrt_mul hδ0.le]
      exact Real.le_sqrt_of_sq_le hsq
    have hrem : 0 ≤ (4 * δ ^ 2 / Real.pi ^ 2) * Real.sqrt 100000 * max 0 ((2 : ℝ) - 1) := by
      positivity
    linarith
  hNu_ge_one := by norm_num

/-- Non-degenerate concrete `ObliquePoloidalMode` witness on `H = ℝ` with `k = 1`, `Qeff = 1`,
`Ra = 10`, `δ = 1/2`, `A_op = (π² + 2) · id ≥ Ared_op = (π² + 1) · id`, `θ_b = 1`, `ψ_δ = 1`,
and `E_k = 100`. -/
def concreteObliquePoloidalMode : ObliquePoloidalMode ℝ where
  k := 1
  Qeff := 1
  Ra := 10
  δ := 1 / 2
  hk := zero_lt_one
  hQeff := zero_lt_one
  hRa := by norm_num
  hδ := ⟨by norm_num, le_rfl⟩
  A_op := (Real.pi ^ 2 + 2) • ContinuousLinearMap.id ℝ ℝ
  Ared_op := (Real.pi ^ 2 + 1) • ContinuousLinearMap.id ℝ ℝ
  A_inv := (Real.pi ^ 2 + 2)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  Ared_inv := (Real.pi ^ 2 + 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  hA_sa := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y; simp [mul_comm, mul_left_comm]
  hAred_sa := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y; simp [mul_comm, mul_left_comm]
  hA_inv_sa := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y; simp [mul_comm, mul_left_comm]
  hAred_inv_sa := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y; simp [mul_comm, mul_left_comm]
  hA_pos := fun x => by
    change 0 ≤ ((Real.pi ^ 2 + 2) * x) * x
    have : 0 ≤ Real.pi ^ 2 + 2 := by positivity
    nlinarith [sq_nonneg x]
  hAred_pos := fun x => by
    change 0 ≤ ((Real.pi ^ 2 + 1) * x) * x
    have : 0 ≤ Real.pi ^ 2 + 1 := by positivity
    nlinarith [sq_nonneg x]
  hA_right_inv := fun x => by
    change (Real.pi ^ 2 + 2) * ((Real.pi ^ 2 + 2)⁻¹ * x) = x
    have hne : Real.pi ^ 2 + 2 ≠ 0 := by positivity
    field_simp
  hAred_right_inv := fun x => by
    change (Real.pi ^ 2 + 1) * ((Real.pi ^ 2 + 1)⁻¹ * x) = x
    have hne : Real.pi ^ 2 + 1 ≠ 0 := by positivity
    field_simp
  hFormDom := fun x => by
    change ((Real.pi ^ 2 + 1) * x) * x ≤ ((Real.pi ^ 2 + 2) * x) * x
    nlinarith [sq_nonneg x]
  θ_b := 1
  ψ_δ := 1
  E_k := 100
  hEk := by norm_num
  hBL := by
    change ((Real.pi ^ 2 + 1)⁻¹ * (1 : ℝ)) * (1 : ℝ) ≤
      (4 * (1 / 2 : ℝ) ^ 2 / (Real.pi ^ 2 * Real.sqrt 1)) ^ 2 * 100
    rw [Real.sqrt_one, mul_one, mul_one, mul_one]
    have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi_lt : Real.pi < 4 := Real.pi_lt_four
    have hpi0 : 0 < Real.pi := Real.pi_pos
    have h1 : (Real.pi ^ 2 + 1)⁻¹ ≤ (1 / 10 : ℝ) := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    have h2 : (1 / 10 : ℝ) ≤ (4 * (1 / 2 : ℝ) ^ 2 / Real.pi ^ 2) ^ 2 * 100 := by
      have hpi2 : Real.pi ^ 2 < 16 := by nlinarith
      have hpi4 : Real.pi ^ 4 < 256 := by nlinarith
      have hsimp : (4 * (1 / 2 : ℝ) ^ 2 / Real.pi ^ 2) ^ 2 * 100 = 100 / Real.pi ^ 4 := by
        field_simp; ring
      rw [hsimp, le_div_iff₀ (by positivity)]
      linarith
    linarith
  hGlob := by
    change ((Real.pi ^ 2 + 1)⁻¹ * (1 : ℝ)) * (1 : ℝ) ≤ 100 / ((Real.pi ^ 2 * 1 + 1 ^ 4) * 1 ^ 2)
    simp only [mul_one, one_pow]
    have hne : 0 < Real.pi ^ 2 + 1 := by positivity
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) hne.le

/-- Non-degenerate concrete `HartmannChannelFlow` witness with strictly positive magnetic field
(`Ha = 1 > 0`, laminar Hartmann solution `u = U_H` at `Re = 10`, `U_m = 1`, `H = 1`, `ν = 1/10`,
`f_turb = f_lam 10 1 = (1/5) hartmannM 1`, with `U_bl d - U_H` orthogonal to `U_H` in `V = ℝ × ℝ`). -/
def concreteHartmannChannelFlow : HartmannChannelFlow (ℝ × ℝ) where
  Re := 10
  Ha := 1
  U_m := 1
  H := 1
  ν := 1 / 10
  Λ₁ := 1.445796
  hRe := by norm_num
  hHa := zero_le_one
  hUm := zero_lt_one
  hH := zero_lt_one
  hν := by norm_num
  hRe_def := by norm_num
  hΛ₁_lo := by norm_num
  hΛ₁_hi := by norm_num
  Qb := fun x y => x.1 * y.1 + x.2 * y.2
  hQb_symm := fun x y => by ring
  hQb_add_left := fun x y z => by simp only [Prod.fst_add, Prod.snd_add]; ring
  hQb_smul_left := fun c x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  hQb_nonneg := fun x => by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
  u := (Real.sqrt ((1 / 2 : ℝ) * f_lam 10 1), 0)
  U_H := (Real.sqrt ((1 / 2 : ℝ) * f_lam 10 1), 0)
  U_bl := fun d =>
    (Real.sqrt ((1 / 2 : ℝ) * f_lam 10 1),
     Real.sqrt (max 0 ((1 / 2 : ℝ) * (f_visc_bl 10 d + f_joule_bl 10 1 d) - (1 / 2 : ℝ) * f_lam 10 1)))
  P := (1 / 2 : ℝ) * f_lam 10 1
  f_turb := f_lam 10 1
  hP_def := by ring
  hEnergy := by
    have hflam_nn : 0 ≤ (1 / 2 : ℝ) * f_lam 10 1 := by
      simp only [f_lam, hartmannM, one_ne_zero, ↓reduceIte, one_pow, one_mul]
      have ht0 : 0 < Real.tanh 1 := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos (Real.sinh_pos_iff.mpr zero_lt_one) (Real.cosh_pos 1)
      have ht1 : Real.tanh 1 < 1 := by
        rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos 1), Real.sinh_eq, Real.cosh_eq]
        linarith [Real.exp_pos (-1 : ℝ)]
      have hden : 0 < 1 - Real.tanh 1 := by linarith
      positivity
    simp only [mul_zero, add_zero]
    rw [← sq, Real.sq_sqrt hflam_nn]
  hLamDiss := by
    have hflam_nn : 0 ≤ (1 / 2 : ℝ) * f_lam 10 1 := by
      simp only [f_lam, hartmannM, one_ne_zero, ↓reduceIte, one_pow, one_mul]
      have ht0 : 0 < Real.tanh 1 := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos (Real.sinh_pos_iff.mpr zero_lt_one) (Real.cosh_pos 1)
      have ht1 : Real.tanh 1 < 1 := by
        rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos 1), Real.sinh_eq, Real.cosh_eq]
        linarith [Real.exp_pos (-1 : ℝ)]
      have hden : 0 < 1 - Real.tanh 1 := by linarith
      positivity
    simp only [mul_zero, add_zero]
    rw [← sq, Real.sq_sqrt hflam_nn]
    ring
  hLamOrth_u := by simp
  hLamOrth_bl := fun d _ => by simp
  hBlDiss := fun d hd => by
    have hd0 : 0 < d := hd.1
    have hd1 : d < 1 := hd.2
    have hM1_le : hartmannM 1 ≤ 27 / 8 := by
      simp only [hartmannM, one_ne_zero, ↓reduceIte, one_pow, one_mul]
      have hexp1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have hexp2 : Real.exp 2 < 7.4 := by
        have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      have ht_eq : Real.tanh 1 / (1 - Real.tanh 1) = (Real.exp 2 - 1) / 2 := by
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
        have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have h2 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have hpos1 : 0 < Real.exp 1 := Real.exp_pos 1
        have hpos2 : 0 < Real.exp (-1) := Real.exp_pos (-1)
        have hch : Real.exp 1 + Real.exp (-1) ≠ 0 := by linarith
        field_simp
        nlinarith [h1, h2]
      rw [ht_eq]; linarith
    have hflam_nn : 0 ≤ (1 / 2 : ℝ) * f_lam 10 1 := by
      simp only [f_lam, hartmannM, one_ne_zero, ↓reduceIte, one_pow, one_mul]
      have ht0 : 0 < Real.tanh 1 := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos (Real.sinh_pos_iff.mpr zero_lt_one) (Real.cosh_pos 1)
      have ht1 : Real.tanh 1 < 1 := by
        rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos 1), Real.sinh_eq, Real.cosh_eq]
        linarith [Real.exp_pos (-1 : ℝ)]
      have hden : 0 < 1 - Real.tanh 1 := by linarith
      positivity
    have hvisc_ge : f_lam 10 1 ≤ f_visc_bl 10 d := by
      simp only [f_lam, f_visc_bl]
      have hdenom_pos : 0 < d * (1 - d / 2) ^ 2 := by nlinarith [sq_pos_of_pos (show 0 < 1 - d / 2 by linarith)]
      have hcubic : d * (1 - d / 2) ^ 2 ≤ 8 / 27 := by
        have h1 : 8 / 27 - d * (1 - d / 2) ^ 2 = (3 * d - 2) ^ 2 * (8 - 3 * d) / 108 := by ring
        have hnn : 0 ≤ (3 * d - 2) ^ 2 * (8 - 3 * d) / 108 := by
          have : 0 ≤ 8 - 3 * d := by linarith
          positivity
        linarith
      have hinv : (27 / 8 : ℝ) ≤ 1 / (d * (1 - d / 2) ^ 2) := by
        rw [le_div_iff₀ hdenom_pos]; linarith
      nlinarith
    have hjoule_nn : 0 ≤ f_joule_bl 10 1 d := by
      simp only [f_joule_bl]
      have : 0 ≤ 1 - 3 * d / 4 := by linarith
      have : 0 < 1 - d / 2 := by linarith
      positivity
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * (f_visc_bl 10 d + f_joule_bl 10 1 d) - (1 / 2 : ℝ) * f_lam 10 1 := by
      linarith
    simp only []
    rw [← sq, Real.sq_sqrt hflam_nn, ← sq, Real.sq_sqrt (le_max_left _ _),
      max_eq_right hnonneg]
    ring
  hWeakMomentum := fun lam d hlam hd => by
    have hflam_nn : 0 ≤ (1 / 2 : ℝ) * f_lam 10 1 := by
      simp only [f_lam, hartmannM, one_ne_zero, ↓reduceIte, one_pow, one_mul]
      have ht0 : 0 < Real.tanh 1 := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos (Real.sinh_pos_iff.mpr zero_lt_one) (Real.cosh_pos 1)
      have ht1 : Real.tanh 1 < 1 := by
        rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos 1), Real.sinh_eq, Real.cosh_eq]
        linarith [Real.exp_pos (-1 : ℝ)]
      have hden : 0 < 1 - Real.tanh 1 := by linarith
      positivity
    refine ⟨0, 0, ?_, ?_, ?_⟩
    · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
        mul_zero, add_zero, sub_zero]
      have h1 : lam * Real.sqrt ((1 / 2 : ℝ) * f_lam 10 1) +
          (1 - lam) * Real.sqrt ((1 / 2 : ℝ) * f_lam 10 1) =
          Real.sqrt ((1 / 2 : ℝ) * f_lam 10 1) := by ring
      rw [h1, ← sq, Real.sq_sqrt hflam_nn]
    · simp only [abs_zero, mul_zero]
      have hReE : 0 < Re_E 1.445796 1 := by
        refine lt_of_lt_of_le ?_ (le_max_left _ _)
        simp only [hartmannM, one_ne_zero, ↓reduceIte, one_pow, one_mul]
        have ht0 : 0 < Real.tanh 1 := by
          rw [Real.tanh_eq_sinh_div_cosh]
          exact div_pos (Real.sinh_pos_iff.mpr zero_lt_one) (Real.cosh_pos 1)
        have ht1 : Real.tanh 1 < 1 := by
          rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos 1), Real.sinh_eq, Real.cosh_eq]
          linarith [Real.exp_pos (-1 : ℝ)]
        have hden : 0 < 1 - Real.tanh 1 := by linarith
        positivity
      have hnonneg : 0 ≤ (10 : ℝ) / Re_E 1.445796 1 := div_nonneg (by norm_num) hReE.le
      have hq : 0 ≤ ((Real.sqrt ((1 / 2 : ℝ) * f_lam 10 1) -
          (lam * Real.sqrt ((1 / 2 : ℝ) * f_lam 10 1) + (1 - lam) * Real.sqrt ((1 / 2 : ℝ) * f_lam 10 1))) *
        (Real.sqrt ((1 / 2 : ℝ) * f_lam 10 1) -
          (lam * Real.sqrt ((1 / 2 : ℝ) * f_lam 10 1) + (1 - lam) * Real.sqrt ((1 / 2 : ℝ) * f_lam 10 1))) +
        (0 - (lam * 0 + (1 - lam) * Real.sqrt (max 0 ((1 / 2 : ℝ) * (f_visc_bl 10 d + f_joule_bl 10 1 d) - (1 / 2 : ℝ) * f_lam 10 1)))) *
        (0 - (lam * 0 + (1 - lam) * Real.sqrt (max 0 ((1 / 2 : ℝ) * (f_visc_bl 10 d + f_joule_bl 10 1 d) - (1 / 2 : ℝ) * f_lam 10 1))))) := by
        nlinarith [sq_nonneg (Real.sqrt ((1 / 2 : ℝ) * f_lam 10 1) -
            (lam * Real.sqrt ((1 / 2 : ℝ) * f_lam 10 1) + (1 - lam) * Real.sqrt ((1 / 2 : ℝ) * f_lam 10 1))),
          sq_nonneg (0 - (lam * 0 + (1 - lam) * Real.sqrt (max 0 ((1 / 2 : ℝ) * (f_visc_bl 10 d + f_joule_bl 10 1 d) - (1 / 2 : ℝ) * f_lam 10 1))))]
      exact mul_nonneg hnonneg hq
    · simp only [abs_zero, mul_zero]
      have hnonneg : 0 ≤ ((2 * Real.sqrt 2 * 10 / Real.pi ^ 2) * (d / (1 - d / 2))) := by
        have hd0 : 0 < d := hd.1
        have hd1 : d < 1 := hd.2
        have : 0 < 1 - d / 2 := by linarith
        positivity
      have hq : 0 ≤ ((Real.sqrt ((1 / 2 : ℝ) * f_lam 10 1) -
          (lam * Real.sqrt ((1 / 2 : ℝ) * f_lam 10 1) + (1 - lam) * Real.sqrt ((1 / 2 : ℝ) * f_lam 10 1))) *
        (Real.sqrt ((1 / 2 : ℝ) * f_lam 10 1) -
          (lam * Real.sqrt ((1 / 2 : ℝ) * f_lam 10 1) + (1 - lam) * Real.sqrt ((1 / 2 : ℝ) * f_lam 10 1))) +
        (0 - (lam * 0 + (1 - lam) * Real.sqrt (max 0 ((1 / 2 : ℝ) * (f_visc_bl 10 d + f_joule_bl 10 1 d) - (1 / 2 : ℝ) * f_lam 10 1)))) *
        (0 - (lam * 0 + (1 - lam) * Real.sqrt (max 0 ((1 / 2 : ℝ) * (f_visc_bl 10 d + f_joule_bl 10 1 d) - (1 / 2 : ℝ) * f_lam 10 1))))) := by
        nlinarith [sq_nonneg (Real.sqrt ((1 / 2 : ℝ) * f_lam 10 1) -
            (lam * Real.sqrt ((1 / 2 : ℝ) * f_lam 10 1) + (1 - lam) * Real.sqrt ((1 / 2 : ℝ) * f_lam 10 1))),
          sq_nonneg (0 - (lam * 0 + (1 - lam) * Real.sqrt (max 0 ((1 / 2 : ℝ) * (f_visc_bl 10 d + f_joule_bl 10 1 d) - (1 / 2 : ℝ) * f_lam 10 1))))]
      exact mul_nonneg hnonneg hq

/-- Non-degenerate concrete `CrushingModalSnapshot` witness realized by the smooth cosine
profile `w(z) = cos(π z / 2)` on `[-1, 1]` (`H = μ = σ = B₀ = 1`, `θ = 0`, single nonzero mode
`k = 1`, `wSupSq = 1`, `wVolSq = 1/2`, `dwVolSq = π² / 8`). -/
def concreteCrushingModalSnapshot : CrushingModalSnapshot Unit where
  H := 1
  μ := 1
  σ := 1
  B0 := 1
  θ := 0
  hH := zero_lt_one
  hμ := zero_lt_one
  hσ := zero_lt_one
  hB0 := zero_lt_one
  hθ := ⟨le_rfl, by positivity⟩
  k := fun _ => 1
  hk := fun _ => zero_lt_one
  wSupSq := fun _ => 1
  hwSupSq := fun _ => zero_le_one
  wVolSq := fun _ => 1 / 2
  hwVolSq := fun _ => by norm_num
  dwVolSq := fun _ => Real.pi ^ 2 / 8
  hdwVolSq := fun _ => by positivity
  ε_inst := 1 / 2 + Real.pi ^ 2 / 8
  hε := by positivity
  hVolLeSup := fun _ => by norm_num
  hFTC := fun _ => by
    have h1 : (1 / 2 : ℝ) * (Real.pi ^ 2 / 8) = (Real.pi / 4) ^ 2 := by ring
    rw [h1, Real.sqrt_sq (by positivity)]
    linarith [Real.pi_gt_three]
  hPoincare := fun _ => by ring_nf; exact le_rfl
  hSumSup := hasSum_fintype _ |>.summable
  hSumVol := hasSum_fintype _ |>.summable
  hSumDiss := hasSum_fintype _ |>.summable
  hDissFloor := by
    rw [tsum_unit]
    simp

/-- Non-degenerate concrete `NoSlip2DizationSnapshot` witness embedding
`concreteCrushingModalSnapshot` plus a nonzero toroidal mode `k = 1, m = 1, torMode = 1`. -/
def concreteNoSlip2DizationSnapshot : NoSlip2DizationSnapshot Unit Unit where
  H := 1
  μ := 1
  σ := 1
  B0 := 1
  hH := zero_lt_one
  hμ := zero_lt_one
  hσ := zero_lt_one
  hB0 := zero_lt_one
  wSnap := concreteCrushingModalSnapshot
  hwH := rfl
  hwμ := rfl
  hwσ := rfl
  hwB0 := rfl
  hwθ := rfl
  k := fun _ => 1
  hk := fun _ => zero_lt_one
  m := fun _ => 1
  hm := fun _ => le_rfl
  torMode := fun _ => 1
  htorMode := fun _ => zero_le_one
  uPolSq := Real.pi ^ 2 / 8
  uMeanSq := 1
  ε_J_pol := Real.pi ^ 2 / 8
  ε_J_tor := (Real.pi / 2) ^ 2 / (1 + (Real.pi / 2) ^ 2)
  ε_J_0 := 1
  ε_tor := (1 + (Real.pi / 2) ^ 2) + (Real.pi / 2) ^ 2 / (1 + (Real.pi / 2) ^ 2)
  ε_tot := 100
  huPol := by positivity
  huMean := zero_le_one
  hε_Jp := by positivity
  hε_Jt := by positivity
  hε_J0 := zero_le_one
  hε_tor := by positivity
  hPolJoule := by
    rw [tsum_unit]
    simp [concreteCrushingModalSnapshot]
  hPolSum := hasSum_fintype _ |>.summable
  hPolEq := by ring
  hMeanEq := by ring
  hSumTor := hasSum_fintype _ |>.summable
  hSumTorDiss := hasSum_fintype _ |>.summable
  hSumTorJoule := hasSum_fintype _ |>.summable
  hTorDiss := by
    rw [tsum_unit]
    simp only [Nat.cast_one, one_mul, mul_one, one_pow]
    ring_nf; exact le_rfl
  hTorJoule := by
    rw [tsum_unit]
    simp only [Nat.cast_one, one_mul, mul_one, one_pow]
    ring_nf; exact le_rfl
  hAllocTotal := by
    simp only [concreteCrushingModalSnapshot]
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hpi0 : 0 < Real.pi := Real.pi_pos
    have hfrac : (Real.pi / 2) ^ 2 / (1 + (Real.pi / 2) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [sq_nonneg (Real.pi / 2)]
    nlinarith
  hAllocJoule := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hpi0 : 0 < Real.pi := Real.pi_pos
    have hfrac : (Real.pi / 2) ^ 2 / (1 + (Real.pi / 2) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [sq_nonneg (Real.pi / 2)]
    nlinarith

end LiquidMetalMHD.Witnesses
