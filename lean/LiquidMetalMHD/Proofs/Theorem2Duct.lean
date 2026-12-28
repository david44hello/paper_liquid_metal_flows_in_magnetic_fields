-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LiquidMetalMHD.Defs
public import LiquidMetalMHD.Proofs.Lemma21PrimalDual
public import LiquidMetalMHD.Proofs.AnalyticFoundations

/-!
# LiquidMetalMHD.Proofs.Theorem2Duct — Standalone Identities and Conditional Reductions for Theorem 2

Proves standalone identities/arithmetic and conditional reductions drawn from **Theorem 2 (`thm:duct`)**
of version 1 of the paper (full PDE Theorem 2 remains open in Lean):
- **Part (a):** Integrable scalar cross-section remainder identity (`theorem2_part_a_total_head_remainder`,
  with constant pressure difference and prescribed inlet flux; time averaging is absent and this
  lemma is not one of the 32 compared declarations), plus the conditional trajectory-averaged
  duct resistance floor (no Jensen step) given `hEnergy` and normalization of a supplied minimizer
  (minimizer existence and Stokes/developed equalities are not formalized).
- **Part (b):** Abstract infimum order preservation, concavity, and endpoint bracket for pointwise
  ordered/affine `D_wall` on one common type `X` (perfect-wall trace-constraint space is not
  modeled separately).
- **Part (c):** Conditional finite-`Ha` insulating-wall and thin conducting-sidewall fringing-field
  lower bounds given `hEnergy` and Step 2.3/2.4 dual estimates `hDualSplit`/`hThomson` (the
  asymptotic `Ω(Ha^{3/2})` specialization and Walker-limit identification are not formalized).
- **Part (d):** Conditional Hunt-jet primal ceiling with certified `C₁ ≤ 0.9269`, `C₂ ≤ 0.3607`
  given `hTrial`; conditional sign-free sidewall flux and `L^∞`/`L²` overshoot given `hFluxSplit`,
  `hDualCore`, `hInfBound`, `hL2Bound`; pure-arithmetic certification at `Δ = 8 b Ha^{-1/2}`;
  and conditional conducting-sidewall lower bound given `hDual`.
-/

@[expose] public section

noncomputable section

namespace LiquidMetalMHD

open MeasureTheory Filter Set Topology
open scoped BigOperators

/-! ## Part (a): Total-Head Remainder Identity and Universal Finite-Re Resistance Floor -/

/-- **Integrable scalar cross-section remainder identity (time averaging absent; not compared):**
whenever `p_in(y,z) - p_out(y,z) = Δp` is constant on `D` and `∫_D u_in = Q_vol`,
`Q_vol (ΔP_tot - Δp) = ∫_D p_out (u_in - u_out) + (ρ/2) ∫_D (|u_in|² u_in - |u_out|² u_out)`. -/
theorem theorem2_part_a_total_head_remainder {D : Type*} [MeasurableSpace D] {μD : Measure D}
    {Q_vol Δp ρ : ℝ} (p_in p_out u_in u_out ke_in ke_out : D → ℝ)
    (hp_const : ∀ y, p_in y - p_out y = Δp)
    (hflux : ∫ y, u_in y ∂μD = Q_vol)
    (hInt1 : Integrable (fun y => (p_in y + (ρ / 2) * ke_in y) * u_in y) μD)
    (hInt2 : Integrable (fun y => (p_out y + (ρ / 2) * ke_out y) * u_out y) μD)
    (hInt_u : Integrable u_in μD)
    (hInt_po : Integrable (fun y => p_out y * (u_in y - u_out y)) μD)
    (hInt_ke : Integrable (fun y => ke_in y * u_in y - ke_out y * u_out y) μD) :
    ((∫ y, (p_in y + (ρ / 2) * ke_in y) * u_in y ∂μD) -
      (∫ y, (p_out y + (ρ / 2) * ke_out y) * u_out y ∂μD)) - Q_vol * Δp =
    (∫ y, p_out y * (u_in y - u_out y) ∂μD) +
      (ρ / 2) * (∫ y, (ke_in y * u_in y - ke_out y * u_out y) ∂μD) := by
  have hdiff : (∫ y, (p_in y + (ρ / 2) * ke_in y) * u_in y ∂μD) -
      (∫ y, (p_out y + (ρ / 2) * ke_out y) * u_out y ∂μD) =
      ∫ y, ((p_in y + (ρ / 2) * ke_in y) * u_in y -
        (p_out y + (ρ / 2) * ke_out y) * u_out y) ∂μD := (integral_sub hInt1 hInt2).symm
  have hQ : Q_vol * Δp = ∫ y, Δp * u_in y ∂μD := by
    rw [integral_const_mul, hflux, mul_comm]
  have hpt : ∀ y, (p_in y + (ρ / 2) * ke_in y) * u_in y -
      (p_out y + (ρ / 2) * ke_out y) * u_out y =
      Δp * u_in y + (p_out y * (u_in y - u_out y) +
        (ρ / 2) * (ke_in y * u_in y - ke_out y * u_out y)) := by
    intro y
    have hp : p_in y = Δp + p_out y := by linarith [hp_const y]
    rw [hp]; ring
  rw [hdiff, hQ]
  have hcongr : (∫ y, ((p_in y + (ρ / 2) * ke_in y) * u_in y -
      (p_out y + (ρ / 2) * ke_out y) * u_out y) ∂μD) =
      ∫ y, (Δp * u_in y + (p_out y * (u_in y - u_out y) +
        (ρ / 2) * (ke_in y * u_in y - ke_out y * u_out y))) ∂μD :=
    integral_congr_ae (Eventually.of_forall hpt)
  have hI_ke2 : Integrable (fun y => (ρ / 2) * (ke_in y * u_in y - ke_out y * u_out y)) μD :=
    hInt_ke.const_mul (ρ / 2)
  have hI_rem : Integrable (fun y => p_out y * (u_in y - u_out y) +
      (ρ / 2) * (ke_in y * u_in y - ke_out y * u_out y)) μD := hInt_po.add hI_ke2
  have hI_ke_eq : (∫ y, (ρ / 2) * (ke_in y * u_in y - ke_out y * u_out y) ∂μD) =
      (ρ / 2) * (∫ y, (ke_in y * u_in y - ke_out y * u_out y) ∂μD) := integral_const_mul _ _
  rw [hcongr, integral_add (hInt_u.const_mul Δp) hI_rem, integral_add hInt_po hI_ke2, hI_ke_eq]
  ring

/-- **Theorem 2(a)(ii) — Universal 3D finite-`Re` resistance floor (`eq:t2_floor`):**
for any admissible trajectory `u : ℝ → X` whose instantaneous dissipation `t ↦ D_fun (u t)`
is integrable on `(0, T_k]` (`T_k > 0`) with long-time average `D_avg` obeying the energy
inequality `D_avg ≤ R_NS * Q_vol²`, instantaneous minimization plus linear time averaging
(with no Jensen step) proves `R_Stokes * Q_vol² ≤ D_avg ≤ R_NS * Q_vol²` and `R_Stokes ≤ R_NS`;
furthermore, any supplied minimizer `x_*` attaining `sInf (Set.range D_fun)` has
`D_fun x_* / Q_vol² = R_Stokes`. -/
theorem theorem2_part_a_resistance_floor {X : Type*} [Nonempty X]
    {Q_vol R_NS D_avg : ℝ} (hQ : 0 < Q_vol)
    (D_fun : X → ℝ) (hD_nn : ∀ x, 0 ≤ D_fun x)
    (u : ℝ → X) (T : ℕ → ℝ) (hT : ∀ k, 0 < T k)
    (hInt : ∀ k, IntegrableOn (fun t => D_fun (u t)) (Ioc 0 (T k)) volume)
    (hAvg : Tendsto (fun k => (∫ t in Ioc 0 (T k), D_fun (u t)) / T k) atTop (nhds D_avg))
    (hEnergy : D_avg ≤ R_NS * Q_vol ^ 2) :
    let R_Stokes := sInf (Set.range D_fun) / Q_vol ^ 2
    R_Stokes * Q_vol ^ 2 ≤ D_avg ∧ D_avg ≤ R_NS * Q_vol ^ 2 ∧ R_Stokes ≤ R_NS ∧
    (∀ x_star : X, D_fun x_star = sInf (Set.range D_fun) →
      D_fun x_star / Q_vol ^ 2 = R_Stokes) := by
  intro R_Stokes
  have hBdd : BddBelow (Set.range D_fun) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hD_nn x⟩
  have hInstMin : sInf (Set.range D_fun) ≤ D_avg := by
    refine ge_of_tendsto hAvg (Eventually.of_forall fun k => ?_)
    have hTk : 0 < T k := hT k
    have hconst_int : IntegrableOn (fun _ : ℝ => sInf (Set.range D_fun)) (Ioc 0 (T k)) volume :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
    have hpt : ∀ t ∈ Ioc 0 (T k), sInf (Set.range D_fun) ≤ D_fun (u t) := fun t _ =>
      csInf_le hBdd ⟨u t, rfl⟩
    have hint_le : (∫ _ in Ioc 0 (T k), sInf (Set.range D_fun)) ≤
        ∫ t in Ioc 0 (T k), D_fun (u t) :=
      setIntegral_mono_on hconst_int (hInt k) measurableSet_Ioc hpt
    have hconst_eq : (∫ _ in Ioc 0 (T k), sInf (Set.range D_fun)) = T k * sInf (Set.range D_fun) := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ T k - 0), sub_zero, smul_eq_mul]
    rw [hconst_eq] at hint_le
    rw [le_div_iff₀ hTk]
    linarith
  have hQ2 : 0 < Q_vol ^ 2 := sq_pos_of_pos hQ
  have hR_mul : R_Stokes * Q_vol ^ 2 = sInf (Set.range D_fun) := by
    dsimp [R_Stokes]; exact div_mul_cancel₀ _ hQ2.ne'
  refine ⟨by linarith, hEnergy, ?_, fun x_star hx => by dsimp [R_Stokes]; rw [hx]⟩
  exact le_of_mul_le_mul_right (by linarith : R_Stokes * Q_vol ^ 2 ≤ R_NS * Q_vol ^ 2) hQ2

/-! ## Part (b): Loewner Monotonicity and Concavity in Wall Conductance -/

/-- **Theorem 2(b) — Abstract infimum order preservation, concavity, and endpoint bracket:**
for nonempty `X`, `Q_vol > 0`, and nonnegative `D_wall : X → C → ℝ`, `R(c) = Q_vol⁻² inf_x D_wall x c`
preserves pointwise order and endpoint brackets and is concave under pointwise affine mixing on
one common type `X` (perfect-wall trace-constraint space is not modeled separately). -/
theorem theorem2_part_b_loewner_concavity {X C : Type*} [Nonempty X]
    {Q_vol : ℝ} (hQ : 0 < Q_vol)
    (D_wall : X → C → ℝ) (hD_nn : ∀ x c, 0 ≤ D_wall x c) :
    let R := fun c => sInf (Set.range fun x => D_wall x c) / Q_vol ^ 2
    (∀ c₁ c₂ : C, (∀ x, D_wall x c₁ ≤ D_wall x c₂) → R c₁ ≤ R c₂) ∧
    (∀ (c₁ c₂ c_mix : C) (lam : ℝ), lam ∈ Icc (0 : ℝ) 1 →
      (∀ x, D_wall x c_mix = (1 - lam) * D_wall x c₁ + lam * D_wall x c₂) →
      (1 - lam) * R c₁ + lam * R c₂ ≤ R c_mix) ∧
    (∀ c_ins c c_perf : C,
      (∀ x, D_wall x c_ins ≤ D_wall x c) →
      (∀ x, D_wall x c ≤ D_wall x c_perf) →
      R c_ins ≤ R c ∧ R c ≤ R c_perf) := by
  intro R
  have hQ2 : 0 < Q_vol ^ 2 := sq_pos_of_pos hQ
  obtain ⟨hMono, hConc⟩ := infimum_mono_and_concave D_wall hD_nn
  refine ⟨fun c₁ c₂ hle => div_le_div_of_nonneg_right (hMono c₁ c₂ hle) hQ2.le, ?_, ?_⟩
  · intro c₁ c₂ c_mix lam hlam haff
    dsimp [R]
    have h1 := div_le_div_of_nonneg_right (hConc c₁ c₂ c_mix lam hlam haff) hQ2.le
    have hlhs : ((1 - lam) * sInf (Set.range fun x => D_wall x c₁) +
        lam * sInf (Set.range fun x => D_wall x c₂)) / Q_vol ^ 2 =
        (1 - lam) * (sInf (Set.range fun x => D_wall x c₁) / Q_vol ^ 2) +
        lam * (sInf (Set.range fun x => D_wall x c₂) / Q_vol ^ 2) := by ring
    linarith
  · intro c_ins c c_perf h1 h2
    exact ⟨div_le_div_of_nonneg_right (hMono c_ins c h1) hQ2.le,
           div_le_div_of_nonneg_right (hMono c c_perf h2) hQ2.le⟩

/-! ## Part (c): Finite-Ha 3D Fringing-Field Pressure-Drop Lower Bounds (`eq:t2_fringe_ins`, `eq:t2_fringe_cond`) -/

/-- Two-term Cauchy–Schwarz helper: `√A √J + √B √V ≤ √(A + B) √(J + V)` for `A, B, J, V ≥ 0`. -/
lemma sqrt_add_cauchy_schwarz {A B J V : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hJ : 0 ≤ J) (hV : 0 ≤ V) :
    Real.sqrt A * Real.sqrt J + Real.sqrt B * Real.sqrt V ≤
      Real.sqrt (A + B) * Real.sqrt (J + V) := by
  have hsq : (Real.sqrt A * Real.sqrt J + Real.sqrt B * Real.sqrt V) ^ 2 ≤
      (A + B) * (J + V) := by
    have hdiff : 0 ≤ (Real.sqrt A * Real.sqrt V - Real.sqrt B * Real.sqrt J) ^ 2 := sq_nonneg _
    rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB,
      Real.sq_sqrt hJ, Real.sq_sqrt hV] at hdiff
    rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB,
      Real.sq_sqrt hJ, Real.sq_sqrt hV]
    nlinarith
  rw [← Real.sqrt_mul (add_nonneg hA hB)]
  exact Real.le_sqrt_of_sq_le hsq

/-- **Theorem 2(c)(i) — Conditional insulating-wall finite-`Ha` fringing-field lower bound (`eq:t2_fringe_ins`):**
for positive parameters/lengths, `δ ∈ (0, a]`, and nonnegative `D_visc, J_diss`, given `hEnergy`
and the Step 2.3 dual split `hDualSplit`, proves `fringeInsulatingFloor σ B₀ U a b Ha L_f L₀ L_eff δ ≤ ΔP_eff`
(asymptotic `Ω(Ha^{3/2})` specialization is not stated separately). -/
theorem theorem2_part_c_i_fringing_insulating
    {μ σ B0 U a b L_f L_0 L_eff δ ΔP_eff D_visc J_diss : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (hB0 : 0 < B0) (hU : 0 < U)
    (ha : 0 < a) (hb : 0 < b) (hLf : 0 < L_f) (hL0 : 0 < L_0) (hLeff : 0 < L_eff)
    (hδ : δ ∈ Ioc (0 : ℝ) a)
    (hDv : 0 ≤ D_visc) (hJd : 0 ≤ J_diss)
    (hEnergy : D_visc + J_diss ≤ (4 * a * b * U) * ΔP_eff)
    -- Step 2.3 Thomson dual + sidewall deficit bound using `N_J = 4b (L_f/δ + 2√(a/δ) coth(L_0/√(a δ)))`
    -- and `∫₀¹ ((1-t)²/2)² dt = 1/20`:
    (hDualSplit :
      let N_J := 4 * b * (L_f / δ + 2 * Real.sqrt (a / δ) * Real.coth (L_0 / Real.sqrt (a * δ)))
      B0 * (4 * a * b * U) ≤
        Real.sqrt (N_J / σ) * Real.sqrt J_diss +
          B0 * Real.sqrt (b * δ ^ 3 / (5 * μ * L_eff)) * Real.sqrt D_visc) :
    let Ha := B0 * b * Real.sqrt (σ / μ)
    fringeInsulatingFloor σ B0 U a b Ha L_f L_0 L_eff δ ≤ ΔP_eff := by
  intro Ha
  have hδ0 : 0 < δ := hδ.1
  have hcoth_pos : 0 < Real.coth (L_0 / Real.sqrt (a * δ)) := by
    rw [Real.coth_eq_cosh_div_sinh]
    exact div_pos (Real.cosh_pos _) (Real.sinh_pos_iff.mpr (by positivity))
  set N_J := 4 * b * (L_f / δ + 2 * Real.sqrt (a / δ) * Real.coth (L_0 / Real.sqrt (a * δ)))
  have hNJ_pos : 0 < N_J := by positivity
  have hA_nn : 0 ≤ N_J / σ := by positivity
  have hB_nn : 0 ≤ B0 ^ 2 * b * δ ^ 3 / (5 * μ * L_eff) := by positivity
  have hB_sqrt : B0 * Real.sqrt (b * δ ^ 3 / (5 * μ * L_eff)) =
      Real.sqrt (B0 ^ 2 * b * δ ^ 3 / (5 * μ * L_eff)) := by
    rw [show B0 ^ 2 * b * δ ^ 3 / (5 * μ * L_eff) = B0 ^ 2 * (b * δ ^ 3 / (5 * μ * L_eff)) by ring,
      Real.sqrt_mul (sq_nonneg B0), Real.sqrt_sq hB0.le]
  have hCS : B0 * (4 * a * b * U) ≤
      Real.sqrt (N_J / σ + B0 ^ 2 * b * δ ^ 3 / (5 * μ * L_eff)) * Real.sqrt (J_diss + D_visc) := by
    have h1 := sqrt_add_cauchy_schwarz hA_nn hB_nn hJd hDv
    rw [← hB_sqrt] at h1
    exact le_trans hDualSplit h1
  have hsq : (B0 * (4 * a * b * U)) ^ 2 ≤
      (N_J / σ + B0 ^ 2 * b * δ ^ 3 / (5 * μ * L_eff)) * (J_diss + D_visc) := by
    have h1 := sq_le_sq' (by linarith [show 0 ≤ B0 * (4 * a * b * U) by positivity]) hCS
    have hR : (Real.sqrt (N_J / σ + B0 ^ 2 * b * δ ^ 3 / (5 * μ * L_eff)) * Real.sqrt (J_diss + D_visc)) ^ 2 =
        (N_J / σ + B0 ^ 2 * b * δ ^ 3 / (5 * μ * L_eff)) * (J_diss + D_visc) := by
      rw [mul_pow, Real.sq_sqrt (add_nonneg hA_nn hB_nn), Real.sq_sqrt (add_nonneg hJd hDv)]
    linarith
  have hcomb : (B0 * (4 * a * b * U)) ^ 2 ≤
      (N_J / σ + B0 ^ 2 * b * δ ^ 3 / (5 * μ * L_eff)) * ((4 * a * b * U) * ΔP_eff) :=
    le_trans hsq (mul_le_mul_of_nonneg_left (by linarith) (add_nonneg hA_nn hB_nn))
  have hHa_sq : Ha ^ 2 = B0 ^ 2 * b ^ 2 * σ / μ := by
    dsimp [Ha]
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hσ.le hμ.le)]
    ring
  set denom := L_f / δ + 2 * Real.sqrt (a / δ) * Real.coth (L_0 / Real.sqrt (a * δ)) +
      Ha ^ 2 * δ ^ 3 / (20 * b ^ 2 * L_eff)
  have hdenom_pos : 0 < denom := by positivity
  have hfac : N_J / σ + B0 ^ 2 * b * δ ^ 3 / (5 * μ * L_eff) = (4 * b / σ) * denom := by
    dsimp [N_J, denom]
    rw [hHa_sq]
    have hσne : σ ≠ 0 := hσ.ne'
    have hμne : μ ≠ 0 := hμ.ne'
    have hbne : b ≠ 0 := hb.ne'
    have hLne : L_eff ≠ 0 := hLeff.ne'
    field_simp; ring
  rw [hfac] at hcomb
  simp only [fringeInsulatingFloor]
  rw [div_le_iff₀ hdenom_pos]
  have hQ_pos : 0 < 4 * a * b * U := by positivity
  have hσ_pos : 0 < σ := hσ
  -- Multiply `hcomb` by `σ / (4 b * (4 a b U))`:
  have hmul : σ * B0 ^ 2 * U * a ≤ ΔP_eff * denom := by
    have hL : (B0 * (4 * a * b * U)) ^ 2 = (4 * b / σ) * (4 * a * b * U) * (σ * B0 ^ 2 * U * a) := by
      have hσne : σ ≠ 0 := hσ.ne'; field_simp
    have hR : (4 * b / σ) * denom * ((4 * a * b * U) * ΔP_eff) =
        (4 * b / σ) * (4 * a * b * U) * (ΔP_eff * denom) := by ring
    rw [hL, hR] at hcomb
    exact le_of_mul_le_mul_left hcomb (by positivity)
  linarith

/-- **Theorem 2(c)(ii) — Conditional thin conducting-sidewall finite-`Ha` fringing-field lower bound (`eq:t2_fringe_cond`):**
for positive parameters/lengths and `c_S > 0`, given `hEnergy` and the Step 2.4 Thomson dual
inequality `hThomson`, proves `fringeConductingFloor σ B₀ U a c_S L_f L₀ ≤ ΔP_eff`
(Walker-limit identification is not stated separately). -/
theorem theorem2_part_c_ii_fringing_conducting
    {σ B0 U a b c_S L_f L_0 ΔP_eff J_diss : ℝ}
    (hσ : 0 < σ) (hB0 : 0 < B0) (hU : 0 < U)
    (ha : 0 < a) (hb : 0 < b) (hcS : 0 < c_S) (hLf : 0 < L_f) (hL0 : 0 < L_0)
    (hEnergy : J_diss ≤ (4 * a * b * U) * ΔP_eff)
    (hThomson :
      (B0 * (4 * a * b * U)) ^ 2 ≤
        J_diss * ((4 * b / σ) * (L_f / (a * c_S) + (2 / Real.sqrt c_S) * Real.coth (L_0 / (a * Real.sqrt c_S))))) :
    fringeConductingFloor σ B0 U a c_S L_f L_0 ≤ ΔP_eff := by
  have hcoth_pos : 0 < Real.coth (L_0 / (a * Real.sqrt c_S)) := by
    rw [Real.coth_eq_cosh_div_sinh]
    exact div_pos (Real.cosh_pos _) (Real.sinh_pos_iff.mpr (by positivity))
  set denom := 2 * Real.coth (L_0 / (a * Real.sqrt c_S)) + L_f / (a * Real.sqrt c_S)
  have hdenom_pos : 0 < denom := by positivity
  have hfac : L_f / (a * c_S) + (2 / Real.sqrt c_S) * Real.coth (L_0 / (a * Real.sqrt c_S)) =
      denom / Real.sqrt c_S := by
    dsimp [denom]
    have hsq : Real.sqrt c_S * Real.sqrt c_S = c_S := Real.mul_self_sqrt hcS.le
    have hne1 : Real.sqrt c_S ≠ 0 := (Real.sqrt_pos.mpr hcS).ne'
    have hne2 : a ≠ 0 := ha.ne'
    have hne3 : c_S ≠ 0 := hcS.ne'
    field_simp
    nlinarith [hsq]
  rw [hfac] at hThomson
  have h1 : (B0 * (4 * a * b * U)) ^ 2 ≤
      ((4 * a * b * U) * ΔP_eff) * ((4 * b / σ) * (denom / Real.sqrt c_S)) :=
    le_trans hThomson (mul_le_mul_of_nonneg_right hEnergy (by positivity))
  simp only [fringeConductingFloor]
  rw [div_mul_eq_mul_div, div_le_iff₀ hdenom_pos]
  have hL : (B0 * (4 * a * b * U)) ^ 2 =
      ((4 * a * b * U) * (4 * b / (σ * Real.sqrt c_S))) * (Real.sqrt c_S * (σ * B0 ^ 2 * U * a)) := by
    have hσne : σ ≠ 0 := hσ.ne'
    have hcsne : Real.sqrt c_S ≠ 0 := (Real.sqrt_pos.mpr hcS).ne'
    field_simp
  have hR : ((4 * a * b * U) * ΔP_eff) * ((4 * b / σ) * (denom / Real.sqrt c_S)) =
      ((4 * a * b * U) * (4 * b / (σ * Real.sqrt c_S))) * (ΔP_eff * denom) := by ring
  rw [hL, hR] at h1
  exact le_of_mul_le_mul_left h1 (by positivity)

/-! ## Part (d): Finite-Parameter Hunt-Jet Ceiling, Sign-Free Overshoot, and Converse -/

/-- Certified numerical bounds `C₁ ≤ 0.9269` and `C₂ ≤ 0.3607` on the Hunt-jet constants. -/
theorem hunt_constants_certified :
    huntC1 ≤ (0.9269 : ℝ) ∧ huntC2 ≤ (0.3607 : ℝ) ∧ 0 < huntC1 ∧ 0 < huntC2 := by
  have h1_pos : 0 < huntC1 := by unfold huntC1; positivity
  have h2_pos : 0 < huntC2 := by unfold huntC2; positivity
  refine ⟨?_, ?_, h1_pos, h2_pos⟩
  · have hpow : huntC1 ^ 4 ≤ (0.9269 : ℝ) ^ 4 := by
      unfold huntC1
      rw [mul_pow, ← Real.rpow_natCast ((504 / 13 : ℝ) ^ ((1 : ℝ) / 4)) 4,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by norm_num) hpow
  · have hpow : huntC2 ^ 4 ≤ (0.3607 : ℝ) ^ 4 := by
      unfold huntC2
      rw [mul_pow, ← Real.rpow_natCast ((13 / 504 : ℝ) ^ ((1 : ℝ) / 4)) 4,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by norm_num) hpow

/-- **Theorem 2(d)(i) — Conditional Hunt-jet primal dissipation ceiling (`eq:t2_hunt_primal`):**
for `μ, a, b > 0` and `Ha ≥ (504/13)^{1/2} (b/a)²`, given the Step 2.5 trial-flow bound `hTrial`,
evaluates at `δ = (504/13)^{1/4} b Ha^{-1/2} ≤ a` to prove
`D_Hunt ≤ (μ Q_vol² / b⁴) (C₁ Ha^{3/2} + C₂ Ha^{1/2})`. -/
theorem theorem2_part_d_i_hunt_primal
    {μ Q_vol a b Ha D_Hunt : ℝ}
    (_hμ : 0 < μ) (ha : 0 < a) (hb : 0 < b)
    (hHa_thr : (504 / 13 : ℝ) ^ ((1 : ℝ) / 2) * (b / a) ^ 2 ≤ Ha)
    (hTrial : ∀ δ ∈ Ioc (0 : ℝ) a,
      D_Hunt ≤ μ * Q_vol ^ 2 *
        (18 / (5 * b * δ ^ 3) + 9 / (10 * b ^ 3 * δ) + 39 * Ha ^ 2 * δ / (140 * b ^ 5))) :
    D_Hunt ≤ (μ * Q_vol ^ 2 / b ^ 4) * (huntC1 * Ha ^ ((3 : ℝ) / 2) + huntC2 * Ha ^ ((1 : ℝ) / 2)) := by
  have hHa : 0 < Ha := lt_of_lt_of_le (by positivity) hHa_thr
  let r : ℝ := (504 / 13 : ℝ) ^ ((1 : ℝ) / 4)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_sq : r ^ 2 = (504 / 13 : ℝ) ^ ((1 : ℝ) / 2) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hr_4 : r ^ 4 = 504 / 13 := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  let δ : ℝ := r * b * Ha ^ (-(1 : ℝ) / 2)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le_a : δ ≤ a := by
    have hsq_le : δ ^ 2 ≤ a ^ 2 := by
      dsimp [δ]
      rw [mul_pow, mul_pow, hr_sq, ← Real.rpow_natCast (Ha ^ (-(1 : ℝ) / 2)) 2,
        ← Real.rpow_mul hHa.le, show -(1 : ℝ) / 2 * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
      have h1 : (504 / 13 : ℝ) ^ ((1 : ℝ) / 2) * b ^ 2 ≤ Ha * a ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hHa_thr (sq_nonneg a)
        have hL : (504 / 13 : ℝ) ^ ((1 : ℝ) / 2) * (b / a) ^ 2 * a ^ 2 =
            (504 / 13 : ℝ) ^ ((1 : ℝ) / 2) * b ^ 2 := by
          have hane : a ≠ 0 := ha.ne'; field_simp
        linarith
      rw [← div_eq_mul_inv, div_le_iff₀ hHa]
      linarith
    exact le_of_sq_le_sq hsq_le ha.le
  have hbound := hTrial δ ⟨hδ_pos, hδ_le_a⟩
  refine le_trans hbound ?_
  have hinv_r : (13 / 504 : ℝ) ^ ((1 : ℝ) / 4) = r⁻¹ := by
    dsimp [r]
    rw [← Real.inv_rpow (by norm_num), inv_div]
  have hpow3 : δ ^ 3 = r ^ 3 * b ^ 3 * Ha ^ (-(3 : ℝ) / 2) := by
    dsimp [δ]
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (Ha ^ (-(1 : ℝ) / 2)) 3,
      ← Real.rpow_mul hHa.le]
    congr 1; norm_num
  have hHa_32 : Ha ^ ((3 : ℝ) / 2) = (Ha ^ (-(3 : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_neg hHa.le]; congr 1; ring
  have hHa_12 : Ha ^ ((1 : ℝ) / 2) = (Ha ^ (-(1 : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_neg hHa.le]; congr 1; ring
  have hHa_2m : Ha ^ 2 * Ha ^ (-(1 : ℝ) / 2) = Ha ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast Ha 2, ← Real.rpow_add hHa]; congr 1; norm_num
  have hEq : μ * Q_vol ^ 2 *
      (18 / (5 * b * δ ^ 3) + 9 / (10 * b ^ 3 * δ) + 39 * Ha ^ 2 * δ / (140 * b ^ 5)) =
      (μ * Q_vol ^ 2 / b ^ 4) * (huntC1 * Ha ^ ((3 : ℝ) / 2) + huntC2 * Ha ^ ((1 : ℝ) / 2)) := by
    rw [hpow3]
    dsimp [δ, huntC1, huntC2]
    rw [hinv_r, hHa_32, hHa_12]
    have hHa_m32_pos : 0 < Ha ^ (-(3 : ℝ) / 2) := Real.rpow_pos_of_pos hHa _
    have hHa_m12_pos : 0 < Ha ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hHa _
    have hrel : Ha ^ 2 * Ha ^ (-(1 : ℝ) / 2) = (Ha ^ (-(3 : ℝ) / 2))⁻¹ := by
      rw [hHa_2m, hHa_32]
    have hEq2 : 39 * Ha ^ 2 * (r * b * Ha ^ (-(1 : ℝ) / 2)) / (140 * b ^ 5) =
        (39 * r / (140 * b ^ 4)) * (Ha ^ (-(3 : ℝ) / 2))⁻¹ := by
      rw [← hrel]; have hbne : b ≠ 0 := hb.ne'; field_simp
    rw [hEq2]
    have hbne : b ≠ 0 := hb.ne'
    have hrne : r ≠ 0 := hr_pos.ne'
    have h1 : 18 / (5 * r ^ 3) + 39 * r / 140 = (13 / 35 : ℝ) * r := by
      have hr4 : r ^ 4 = 504 / 13 := hr_4
      field_simp
      nlinarith [hr4]
    have hTerm1 : 18 / (5 * b * (r ^ 3 * b ^ 3 * Ha ^ (-(3 : ℝ) / 2))) +
        39 * r / (140 * b ^ 4) * (Ha ^ (-(3 : ℝ) / 2))⁻¹ =
        ((13 / 35 : ℝ) * r / b ^ 4) * (Ha ^ (-(3 : ℝ) / 2))⁻¹ := by
      have hfactor : 18 / (5 * b * (r ^ 3 * b ^ 3 * Ha ^ (-(3 : ℝ) / 2))) +
          39 * r / (140 * b ^ 4) * (Ha ^ (-(3 : ℝ) / 2))⁻¹ =
          ((18 / (5 * r ^ 3) + 39 * r / 140) / b ^ 4) * (Ha ^ (-(3 : ℝ) / 2))⁻¹ := by
        field_simp
      rw [hfactor, h1]
    have hTerm2 : 9 / (10 * b ^ 3 * (r * b * Ha ^ (-(1 : ℝ) / 2))) =
        ((9 / 10 : ℝ) * r⁻¹ / b ^ 4) * (Ha ^ (-(1 : ℝ) / 2))⁻¹ := by
      field_simp
    have hsum : 18 / (5 * b * (r ^ 3 * b ^ 3 * Ha ^ (-(3 : ℝ) / 2))) +
        9 / (10 * b ^ 3 * (r * b * Ha ^ (-(1 : ℝ) / 2))) +
        39 * r / (140 * b ^ 4) * (Ha ^ (-(3 : ℝ) / 2))⁻¹ =
        ((13 / 35 : ℝ) * r / b ^ 4) * (Ha ^ (-(3 : ℝ) / 2))⁻¹ +
        ((9 / 10 : ℝ) * r⁻¹ / b ^ 4) * (Ha ^ (-(1 : ℝ) / 2))⁻¹ := by
      linarith [hTerm1, hTerm2]
    rw [hsum]
    ring
  exact hEq.le

/-- **Theorem 2(d)(ii) — Conditional sign-free Hunt-jet sidewall flux and overshoot (`eq:t2_hunt_overshoot`):**
for `a, b, Ha, Q_vol > 0`, `Δ ∈ (0, a]`, and nonnegative `uInf, uL2Sq`, given `hFluxSplit`,
`hDualCore`, `hInfBound`, and `hL2Bound`, proves the sidewall flux and `L^∞`/`L²` overshoot bounds
(the paper's `Ha ≥ (504/13)^{1/2} (b/a)²` threshold is not a Lean hypothesis and stands behind `hDualCore`). -/
theorem theorem2_part_d_ii_hunt_overshoot
    {a b Ha Q_vol Δ uInf uL2Sq signedSidewallFlux coreFlux : ℝ}
    (ha : 0 < a) (hb : 0 < b) (_hHa : 0 < Ha) (hQ : 0 < Q_vol)
    (hΔ : Δ ∈ Ioc (0 : ℝ) a)
    (huInf : 0 ≤ uInf) (huL2 : 0 ≤ uL2Sq)
    (hFluxSplit : coreFlux + signedSidewallFlux = Q_vol)
    (hDualCore : |coreFlux| ≤ huntEta a b Ha Δ * Q_vol)
    (hInfBound : signedSidewallFlux ≤ (2 * b * Δ) * uInf)
    (hL2Bound : signedSidewallFlux ≤ Real.sqrt (4 * b * Δ / 3) * Real.sqrt uL2Sq) :
    let U := Q_vol / (4 * a * b)
    let uSqAvg := uL2Sq / (4 * a * b)
    (1 - huntEta a b Ha Δ) * Q_vol ≤ signedSidewallFlux ∧
    (2 * a / Δ) * max 0 (1 - huntEta a b Ha Δ) ≤ uInf / U ∧
    (3 * a / Δ) * (max 0 (1 - huntEta a b Ha Δ)) ^ 2 ≤ uSqAvg / U ^ 2 := by
  intro U uSqAvg
  have hΔ0 : 0 < Δ := hΔ.1
  have hU_pos : 0 < U := by dsimp [U]; positivity
  have hside : (1 - huntEta a b Ha Δ) * Q_vol ≤ signedSidewallFlux := by
    have h1 := le_abs_self coreFlux
    linarith
  refine ⟨hside, ?_, ?_⟩
  · by_cases hpos : 0 ≤ 1 - huntEta a b Ha Δ
    · rw [max_eq_right hpos]
      have h1 : (1 - huntEta a b Ha Δ) * Q_vol ≤ (2 * b * Δ) * uInf := le_trans hside hInfBound
      rw [le_div_iff₀ hU_pos]
      dsimp [U]
      have hbne : b ≠ 0 := hb.ne'
      have hΔne : Δ ≠ 0 := hΔ0.ne'
      have hane : a ≠ 0 := ha.ne'
      have hL : (2 * a / Δ) * (1 - huntEta a b Ha Δ) * (Q_vol / (4 * a * b)) =
          ((1 - huntEta a b Ha Δ) * Q_vol) / (2 * b * Δ) := by field_simp; ring
      rw [hL, div_le_iff₀ (by positivity : 0 < 2 * b * Δ)]
      linarith
    · rw [max_eq_left (le_of_not_ge hpos), mul_zero]
      exact div_nonneg huInf hU_pos.le
  · by_cases hpos : 0 ≤ 1 - huntEta a b Ha Δ
    · rw [max_eq_right hpos]
      have h1 : (1 - huntEta a b Ha Δ) * Q_vol ≤
          Real.sqrt (4 * b * Δ / 3) * Real.sqrt uL2Sq := le_trans hside hL2Bound
      have hsq : ((1 - huntEta a b Ha Δ) * Q_vol) ^ 2 ≤ (4 * b * Δ / 3) * uL2Sq := by
        have h2 := sq_le_sq' (by linarith [mul_nonneg hpos hQ.le]) h1
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt huL2] at h2
        nlinarith [show ((1 - huntEta a b Ha Δ) * Q_vol) ^ 2 = (1 - huntEta a b Ha Δ) ^ 2 * Q_vol ^ 2 by ring]
      rw [le_div_iff₀ (sq_pos_of_pos hU_pos)]
      dsimp [U, uSqAvg]
      have hbne : b ≠ 0 := hb.ne'
      have hΔne : Δ ≠ 0 := hΔ0.ne'
      have hane : a ≠ 0 := ha.ne'
      have hL : (3 * a / Δ) * (1 - huntEta a b Ha Δ) ^ 2 * (Q_vol / (4 * a * b)) ^ 2 =
          ((1 - huntEta a b Ha Δ) * Q_vol) ^ 2 / (16 * a * b ^ 2 * Δ / 3) := by field_simp; ring
      have hR : uL2Sq / (4 * a * b) = ((4 * b * Δ / 3) * uL2Sq) / (16 * a * b ^ 2 * Δ / 3) := by
        field_simp; ring
      rw [hL, hR]
      exact div_le_div_of_nonneg_right hsq (by positivity)
    · rw [max_eq_left (le_of_not_ge hpos), zero_pow two_ne_zero, mul_zero]
      exact div_nonneg (div_nonneg huL2 (by positivity)) (sq_nonneg U)

/-- **Certified explicit Hunt-jet strip width `Δ = 8 b Ha^{-1/2}`:**
for all `Ha ≥ max(64 (b/a)², 1600 (a/b)²)`, `Δ ∈ (0, a]`, `huntEta a b Ha Δ ≤ 1/2`,
`(2a/Δ) (1 - η(Δ))_+ ≥ (1/8) (a/b) Ha^{1/2}`, and `(3a/Δ) (1 - η(Δ))_+² ≥ (3/32) (a/b) Ha^{1/2}`. -/
theorem hunt_explicit_strip_certified {a b Ha : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hHa : max (64 * (b / a) ^ 2) (1600 * (a / b) ^ 2) ≤ Ha) :
    let Δ := 8 * b * Ha ^ (-(1 : ℝ) / 2)
    Δ ∈ Ioc (0 : ℝ) a ∧
    huntEta a b Ha Δ ≤ 1 / 2 ∧
    (1 / 8 : ℝ) * (a / b) * Ha ^ ((1 : ℝ) / 2) ≤ (2 * a / Δ) * max 0 (1 - huntEta a b Ha Δ) ∧
    (3 / 32 : ℝ) * (a / b) * Ha ^ ((1 : ℝ) / 2) ≤
      (3 * a / Δ) * (max 0 (1 - huntEta a b Ha Δ)) ^ 2 := by
  intro Δ
  have hHa1 : 64 * (b / a) ^ 2 ≤ Ha := le_trans (le_max_left _ _) hHa
  have hHa2 : 1600 * (a / b) ^ 2 ≤ Ha := le_trans (le_max_right _ _) hHa
  have hHa_pos : 0 < Ha := lt_of_lt_of_le (by positivity) hHa1
  have hHa_ge_320 : (320 : ℝ) ≤ Ha := by
    have hprod : (320 : ℝ) ^ 2 ≤ Ha ^ 2 := by
      have h1 : (64 * (b / a) ^ 2) * (1600 * (a / b) ^ 2) = 102400 := by
        have hane : a ≠ 0 := ha.ne'; have hbne : b ≠ 0 := hb.ne'; field_simp; ring
      have h2 : (64 * (b / a) ^ 2) * (1600 * (a / b) ^ 2) ≤ Ha * Ha :=
        mul_le_mul hHa1 hHa2 (by positivity) hHa_pos.le
      nlinarith
    exact le_of_sq_le_sq hprod hHa_pos.le
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hHa_m12_pos : 0 < Ha ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hHa_pos _
  have hHa_12_eq : (Ha ^ (-(1 : ℝ) / 2))⁻¹ = Ha ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_neg hHa_pos.le]; congr 1; ring
  have hΔ_le_a : Δ ≤ a := by
    have hsq : Δ ^ 2 ≤ a ^ 2 := by
      dsimp [Δ]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (Ha ^ (-(1 : ℝ) / 2)) 2,
        ← Real.rpow_mul hHa_pos.le, show -(1 : ℝ) / 2 * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
      have hmul := mul_le_mul_of_nonneg_right hHa1 (sq_nonneg a)
      have hL : 64 * (b / a) ^ 2 * a ^ 2 = 64 * b ^ 2 := by
        have hane : a ≠ 0 := ha.ne'; field_simp
      rw [← div_eq_mul_inv, div_le_iff₀ hHa_pos]
      nlinarith
    exact le_of_sq_le_sq hsq ha.le
  -- Bound `(a/b) Ha^{-1/2} ≤ 1/40`
  have hab_Ha : (a / b) * Ha ^ (-(1 : ℝ) / 2) ≤ 1 / 40 := by
    have hsq : ((a / b) * Ha ^ (-(1 : ℝ) / 2)) ^ 2 ≤ (1 / 40 : ℝ) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (Ha ^ (-(1 : ℝ) / 2)) 2,
        ← Real.rpow_mul hHa_pos.le, show -(1 : ℝ) / 2 * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one,
        ← div_eq_mul_inv, div_le_iff₀ hHa_pos]
      linarith
    exact le_of_sq_le_sq hsq (by norm_num)
  have hC := hunt_constants_certified
  have hEta_le : huntEta a b Ha Δ ≤ 1 / 2 := by
    unfold huntEta
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    -- Factor `Ha^{-1/2}` out of the second factor into the first:
    have hHa_m32 : Ha ^ (-(3 : ℝ) / 2) = Ha ^ (-(1 : ℝ) / 2) * Ha⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hHa_pos]; congr 1; norm_num
    rw [hHa_m32]
    have hrew : (4 * (a / b) + 4 * b / (3 * Δ)) *
        (huntC1 * Ha ^ (-(1 : ℝ) / 2) + huntC2 * (Ha ^ (-(1 : ℝ) / 2) * Ha⁻¹)) =
        (4 * ((a / b) * Ha ^ (-(1 : ℝ) / 2)) + 1 / 6) * (huntC1 + huntC2 * Ha⁻¹) := by
      dsimp [Δ]
      have hbne : b ≠ 0 := hb.ne'
      have hne : Ha ^ (-(1 : ℝ) / 2) ≠ 0 := hHa_m12_pos.ne'
      field_simp; ring
    rw [hrew]
    have hF1 : 4 * ((a / b) * Ha ^ (-(1 : ℝ) / 2)) + 1 / 6 ≤ 4 * (1 / 40 : ℝ) + 1 / 6 := by
      linarith
    have hInv : Ha⁻¹ ≤ 1 / 320 := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hHa_ge_320
    have hF2 : huntC1 + huntC2 * Ha⁻¹ ≤ 0.9269 + 0.3607 * (1 / 320) := by
      have h2 := mul_le_mul_of_nonneg_left hInv hC.2.2.2.le
      linarith [hC.1, hC.2.1]
    have hprod : (4 * ((a / b) * Ha ^ (-(1 : ℝ) / 2)) + 1 / 6) * (huntC1 + huntC2 * Ha⁻¹) ≤
        (4 * (1 / 40 : ℝ) + 1 / 6) * (0.9269 + 0.3607 * (1 / 320)) :=
      mul_le_mul hF1 hF2 (by positivity [hC.2.2.1, hC.2.2.2]) (by norm_num)
    linarith [hprod, show (4 * (1 / 40 : ℝ) + 1 / 6) * (0.9269 + 0.3607 * (1 / 320)) ≤ (1 / 2 : ℝ) ^ 2 by norm_num]
  have h1m : (1 / 2 : ℝ) ≤ max 0 (1 - huntEta a b Ha Δ) :=
    le_trans (by linarith) (le_max_right _ _)
  have h2aΔ : 2 * a / Δ = (1 / 4 : ℝ) * (a / b) * Ha ^ ((1 : ℝ) / 2) := by
    dsimp [Δ]
    rw [← hHa_12_eq]
    have hbne : b ≠ 0 := hb.ne'
    have hne : Ha ^ (-(1 : ℝ) / 2) ≠ 0 := hHa_m12_pos.ne'
    field_simp; ring
  have h3aΔ : 3 * a / Δ = (3 / 8 : ℝ) * (a / b) * Ha ^ ((1 : ℝ) / 2) := by
    dsimp [Δ]
    rw [← hHa_12_eq]
    have hbne : b ≠ 0 := hb.ne'
    have hne : Ha ^ (-(1 : ℝ) / 2) ≠ 0 := hHa_m12_pos.ne'
    field_simp
  refine ⟨⟨hΔ_pos, hΔ_le_a⟩, hEta_le, ?_, ?_⟩
  · rw [h2aΔ]
    have := mul_le_mul_of_nonneg_left h1m (by positivity : 0 ≤ (1 / 4 : ℝ) * (a / b) * Ha ^ ((1 : ℝ) / 2))
    linarith
  · rw [h3aΔ]
    have hsq : (1 / 4 : ℝ) ≤ (max 0 (1 - huntEta a b Ha Δ)) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (3 / 8 : ℝ) * (a / b) * Ha ^ ((1 : ℝ) / 2))
    linarith

/-- **Theorem 2(d)(iii) — Conditional conducting-sidewall converse lower bound:**
for `σ, B₀, a, b, c_S > 0`, given `hDual`, proves the conducting-sidewall dissipation lower bound
(giving an `Ha²` lower bound for fixed positive flux, geometry, viscosity, fluid conductivity, and `c_S`). -/
theorem theorem2_part_d_iii_conducting_converse
    {σ B0 Q_vol a b c_S D_cond : ℝ}
    (hσ : 0 < σ) (hB0 : 0 < B0) (ha : 0 < a) (hb : 0 < b) (hcS : 0 < c_S)
    (hDual : (B0 * Q_vol) ^ 2 ≤ D_cond * ((4 * a * b + 4 * b ^ 3 / (3 * a * c_S)) / σ)) :
    huntConverseCoeff a b c_S * (σ * B0 ^ 2 * Q_vol ^ 2 / (4 * a * b)) ≤ D_cond := by
  have hden1 : 0 < c_S + b ^ 2 / (3 * a ^ 2) := by positivity
  have hden2 : 0 < (4 * a * b + 4 * b ^ 3 / (3 * a * c_S)) / σ := by positivity
  have hEq : (4 * a * b + 4 * b ^ 3 / (3 * a * c_S)) / σ =
      (4 * a * b / (σ * c_S)) * (c_S + b ^ 2 / (3 * a ^ 2)) := by
    have hane : a ≠ 0 := ha.ne'; have hcne : c_S ≠ 0 := hcS.ne'; have hσne : σ ≠ 0 := hσ.ne'
    field_simp
  rw [hEq] at hDual
  simp only [huntConverseCoeff]
  have hL : (c_S / (c_S + b ^ 2 / (3 * a ^ 2))) * (σ * B0 ^ 2 * Q_vol ^ 2 / (4 * a * b)) =
      (B0 * Q_vol) ^ 2 / ((4 * a * b / (σ * c_S)) * (c_S + b ^ 2 / (3 * a ^ 2))) := by
    have hane : a ≠ 0 := ha.ne'; have hbne : b ≠ 0 := hb.ne'
    have hcne : c_S ≠ 0 := hcS.ne'; have hσne : σ ≠ 0 := hσ.ne'
    have hdne : c_S + b ^ 2 / (3 * a ^ 2) ≠ 0 := hden1.ne'
    field_simp
  rw [hL, div_le_iff₀ (by positivity)]
  linarith

/-! ## Part (b) Direct Lemma 2.1 Derivation & Part (c)(i) Explicit `Ω(Ha^{3/2})` Specialization -/

/-- **Theorem 2(b) directly from Lemma 2.1 (`PrimalDualSystem`):**
given any family `S : C → PrimalDualSystem H L` sharing a common gradient map `G`, a nonempty
admissible flow class `X` with nonnegative viscous dissipation `D_visc` and EMF `E_star`,
`R(c) := Q_vol⁻² inf_{u ∈ X} (D_visc u + (S c).J_tot (E_star u))` is monotone nondecreasing
and concave in the passive wall form `W_wall` (without assuming `D_tot` is affine in `c`). -/
theorem theorem2_part_b_from_primalDual {H L X C : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    [Nonempty X] {Q_vol : ℝ} (hQ : 0 < Q_vol)
    (G : H →L[ℝ] L) (S : C → PrimalDualSystem H L) (hG : ∀ c, (S c).G = G)
    (D_visc : X → ℝ) (hDv : ∀ u, 0 ≤ D_visc u) (E_star : X → L) :
    let R := fun c => sInf (Set.range fun u : X => D_visc u + (S c).J_tot (E_star u)) / Q_vol ^ 2
    (∀ c₁ c₂ : C, (∀ η : H, (S c₁).W_wall η ≤ (S c₂).W_wall η) → R c₁ ≤ R c₂) ∧
    (∀ (c₁ c₂ c_mix : C) (lam : ℝ), lam ∈ Icc (0 : ℝ) 1 →
      (∀ η : H, (1 - lam) * (S c₁).W_wall η + lam * (S c₂).W_wall η ≤ (S c_mix).W_wall η) →
      (1 - lam) * R c₁ + lam * R c₂ ≤ R c_mix) ∧
    (∀ c_ins c c_perf : C,
      (∀ η : H, (S c_ins).W_wall η ≤ (S c).W_wall η) →
      (∀ η : H, (S c).W_wall η ≤ (S c_perf).W_wall η) →
      R c_ins ≤ R c ∧ R c ≤ R c_perf) := by
  intro R
  have hQ2 : 0 < Q_vol ^ 2 := sq_pos_of_pos hQ
  obtain ⟨hMono, hConc, hBrack⟩ := primalDual_total_infimum_mono_and_concave G S hG D_visc hDv E_star
  refine ⟨fun c₁ c₂ hle => div_le_div_of_nonneg_right (hMono c₁ c₂ hle) hQ2.le, ?_, ?_⟩
  · intro c₁ c₂ c_mix lam hlam hwall
    dsimp [R]
    have h1 := div_le_div_of_nonneg_right (hConc c₁ c₂ c_mix lam hlam hwall) hQ2.le
    have hlhs : ((1 - lam) * sInf (Set.range fun u : X => D_visc u + (S c₁).J_tot (E_star u)) +
        lam * sInf (Set.range fun u : X => D_visc u + (S c₂).J_tot (E_star u))) / Q_vol ^ 2 =
        (1 - lam) * (sInf (Set.range fun u : X => D_visc u + (S c₁).J_tot (E_star u)) / Q_vol ^ 2) +
        lam * (sInf (Set.range fun u : X => D_visc u + (S c₂).J_tot (E_star u)) / Q_vol ^ 2) := by ring
    linarith
  · intro c_ins c c_perf h1 h2
    obtain ⟨hA, hB⟩ := hBrack c_ins c c_perf h1 h2
    exact ⟨div_le_div_of_nonneg_right hA hQ2.le, div_le_div_of_nonneg_right hB hQ2.le⟩

/-- `Real.coth` is strictly decreasing on `(0, ∞)`. -/
private lemma coth_antiOn_Ioi : AntitoneOn Real.coth (Ioi 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hEq : ∀ x > 0, Real.coth x = 1 + 2 / (Real.exp (2 * x) - 1) := fun x hx => by
      rw [Real.coth_eq_cosh_div_sinh, Real.cosh_eq, Real.sinh_eq]
      have h1 : Real.exp x * Real.exp x = Real.exp (2 * x) := by rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hpos : 0 < Real.exp x := Real.exp_pos x
      have hexp : 1 < Real.exp (2 * x) := Real.one_lt_exp_iff.mpr (by linarith)
      have hden : Real.exp (2 * x) - 1 ≠ 0 := by linarith
      have hsh : Real.exp x - Real.exp (-x) ≠ 0 := by
        have : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
        linarith
      rw [show (Real.exp x + Real.exp (-x)) / 2 / ((Real.exp x - Real.exp (-x)) / 2) =
          ((Real.exp x + Real.exp (-x)) * Real.exp x) / ((Real.exp x - Real.exp (-x)) * Real.exp x) by
        field_simp]
      rw [add_mul, sub_mul, h1, h2]
      field_simp; ring
    rw [hEq a ha, hEq b hb]
    have hexp_a : 0 < Real.exp (2 * a) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith [ha.out]))
    have hle_exp : Real.exp (2 * a) - 1 ≤ Real.exp (2 * b) - 1 := by
      linarith [Real.exp_le_exp.mpr (show 2 * a ≤ 2 * b by linarith)]
    have hdiv := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 2 by norm_num) hexp_a hle_exp
    linarith

/-- **Theorem 2(c)(i) explicit `Ω(Ha^{3/2})` (`k_3D = Ω(Ha^{-1/2})`) high-`Ha` specialization:**
for positive parameters/lengths and `Ha ≥ ((20/3) b² L_f L_eff)^{1/2} / a²`, choosing
`δ = ((20/3) b² L_f L_eff)^{1/4} Ha^{-1/2} ∈ (0, a]` yields the explicit lower bound
`C_geom · (σ B₀² U a) · Ha^{-1/2} = C_geom · (μ U a / b²) · Ha^{3/2} ≤ fringeInsulatingFloor ...`,
where `C_geom = ((20/3) b² L_f L_eff)^{1/4} / ((4/3) L_f + 2 a coth(L_0 / a)) > 0`. -/
theorem theorem2_part_c_i_high_Ha_scaling
    {μ σ B0 U a b L_f L_0 L_eff : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (hB0 : 0 < B0) (hU : 0 < U)
    (ha : 0 < a) (hb : 0 < b) (hLf : 0 < L_f) (hL0 : 0 < L_0) (hLeff : 0 < L_eff)
    (hHa_thr : ((20 / 3 : ℝ) * b ^ 2 * L_f * L_eff) ^ ((1 : ℝ) / 2) / a ^ 2 ≤
      B0 * b * Real.sqrt (σ / μ)) :
    let Ha := B0 * b * Real.sqrt (σ / μ)
    let δ := ((20 / 3 : ℝ) * b ^ 2 * L_f * L_eff) ^ ((1 : ℝ) / 4) * Ha ^ (-(1 : ℝ) / 2)
    let C_geom := ((20 / 3 : ℝ) * b ^ 2 * L_f * L_eff) ^ ((1 : ℝ) / 4) /
      ((4 / 3 : ℝ) * L_f + 2 * a * Real.coth (L_0 / a))
    δ ∈ Ioc (0 : ℝ) a ∧
    0 < C_geom ∧
    C_geom * (μ * U * a / b ^ 2) * Ha ^ ((3 : ℝ) / 2) =
      C_geom * (σ * B0 ^ 2 * U * a) * Ha ^ (-(1 : ℝ) / 2) ∧
    C_geom * (μ * U * a / b ^ 2) * Ha ^ ((3 : ℝ) / 2) ≤
      fringeInsulatingFloor σ B0 U a b Ha L_f L_0 L_eff δ := by
  intro Ha δ C_geom
  have hHa : 0 < Ha := by dsimp [Ha]; positivity
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  set A := (20 / 3 : ℝ) * b ^ 2 * L_f * L_eff
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hδ_sq : δ ^ 2 = A ^ ((1 : ℝ) / 2) * Ha⁻¹ := by
    dsimp [δ, A]
    rw [mul_pow, ← Real.rpow_natCast (A ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hA_pos.le,
      ← Real.rpow_natCast (Ha ^ (-(1 : ℝ) / 2)) 2, ← Real.rpow_mul hHa.le]
    norm_num; rw [Real.rpow_neg_one]
  have hδ_le_a : δ ≤ a := by
    have hsq : δ ^ 2 ≤ a ^ 2 := by
      rw [hδ_sq, ← div_eq_mul_inv, div_le_iff₀ hHa]
      have := (div_le_iff₀ (sq_pos_of_pos ha)).mp hHa_thr
      dsimp [A, Ha] at *; linarith
    exact le_of_sq_le_sq hsq ha.le
  have hcoth_a_pos : 0 < Real.coth (L_0 / a) := by
    rw [Real.coth_eq_cosh_div_sinh]
    exact div_pos (Real.cosh_pos _) (Real.sinh_pos_iff.mpr (div_pos hL0 ha))
  have hC_pos : 0 < C_geom := by dsimp [C_geom]; positivity
  have hHa_sq : Ha ^ 2 = σ * B0 ^ 2 * b ^ 2 / μ := by
    dsimp [Ha]; rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hσ.le hμ.le)]; ring
  have hScaleEq : C_geom * (μ * U * a / b ^ 2) * Ha ^ ((3 : ℝ) / 2) =
      C_geom * (σ * B0 ^ 2 * U * a) * Ha ^ (-(1 : ℝ) / 2) := by
    have hpow : Ha ^ ((3 : ℝ) / 2) = Ha ^ 2 * Ha ^ (-(1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast Ha 2, ← Real.rpow_add hHa]; congr 1; norm_num
    rw [hpow, hHa_sq]
    have hμne : μ ≠ 0 := hμ.ne'; have hbne : b ≠ 0 := hb.ne'
    field_simp
  -- Bound the denominator of `fringeInsulatingFloor` by `((4/3) L_f + 2 a coth(L_0/a)) / δ`:
  have hδ_4 : δ ^ 4 = A * Ha ^ (-2 : ℝ) := by
    dsimp [δ]
    rw [mul_pow, ← Real.rpow_natCast (A ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hA_pos.le,
      ← Real.rpow_natCast (Ha ^ (-(1 : ℝ) / 2)) 4, ← Real.rpow_mul hHa.le]
    norm_num
  have h3rd : Ha ^ 2 * δ ^ 3 / (20 * b ^ 2 * L_eff) = L_f / (3 * δ) := by
    have hmul : Ha ^ 2 * δ ^ 4 = A := by
      rw [hδ_4, ← Real.rpow_natCast Ha 2]
      have hpow0 : Ha ^ ((2 : ℕ) : ℝ) * (A * Ha ^ (-2 : ℝ)) = A * (Ha ^ (2 : ℝ) * Ha ^ (-2 : ℝ)) := by
        norm_num; ring
      rw [hpow0, ← Real.rpow_add hHa]; norm_num
    have hδne : δ ≠ 0 := hδ_pos.ne'
    have hbne : b ≠ 0 := hb.ne'
    have hLne : L_eff ≠ 0 := hLeff.ne'
    rw [div_eq_div_iff (by positivity) (by positivity)]
    have hL : Ha ^ 2 * δ ^ 3 * (3 * δ) = 3 * (Ha ^ 2 * δ ^ 4) := by ring
    rw [hL, hmul]; dsimp [A]; ring
  have hmid : 2 * Real.sqrt (a / δ) * Real.coth (L_0 / Real.sqrt (a * δ)) ≤
      (2 * a * Real.coth (L_0 / a)) / δ := by
    have hsqrt_le : Real.sqrt (a / δ) ≤ a / δ := by
      have hge1 : 1 ≤ a / δ := (one_le_div hδ_pos).mpr hδ_le_a
      have hsq : Real.sqrt (a / δ) ^ 2 ≤ (a / δ) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; nlinarith
      exact le_of_sq_le_sq hsq (by positivity)
    have harg_ge : L_0 / a ≤ L_0 / Real.sqrt (a * δ) := by
      apply div_le_div_of_nonneg_left hL0.le (by positivity)
      have hsq : Real.sqrt (a * δ) ^ 2 ≤ a ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; nlinarith
      exact le_of_sq_le_sq hsq ha.le
    have hcoth_le : Real.coth (L_0 / Real.sqrt (a * δ)) ≤ Real.coth (L_0 / a) :=
      coth_antiOn_Ioi (div_pos hL0 ha) (div_pos hL0 (by positivity)) harg_ge
    have hcoth_pos : 0 < Real.coth (L_0 / Real.sqrt (a * δ)) := by
      rw [Real.coth_eq_cosh_div_sinh]
      exact div_pos (Real.cosh_pos _) (Real.sinh_pos_iff.mpr (by positivity))
    have hprod := mul_le_mul hsqrt_le hcoth_le hcoth_pos.le (by positivity)
    linarith [show 2 * (a / δ * Real.coth (L_0 / a)) = 2 * a * Real.coth (L_0 / a) / δ by ring]
  have hdenom_le : L_f / δ + 2 * Real.sqrt (a / δ) * Real.coth (L_0 / Real.sqrt (a * δ)) +
      Ha ^ 2 * δ ^ 3 / (20 * b ^ 2 * L_eff) ≤
      ((4 / 3 : ℝ) * L_f + 2 * a * Real.coth (L_0 / a)) / δ := by
    rw [h3rd]
    have hsum : L_f / δ + L_f / (3 * δ) = ((4 / 3 : ℝ) * L_f) / δ := by field_simp [hδ_pos.ne']; ring
    have hadd : ((4 / 3 : ℝ) * L_f) / δ + (2 * a * Real.coth (L_0 / a)) / δ =
        ((4 / 3 : ℝ) * L_f + 2 * a * Real.coth (L_0 / a)) / δ := by ring
    linarith
  have hdenom_pos : 0 < L_f / δ + 2 * Real.sqrt (a / δ) * Real.coth (L_0 / Real.sqrt (a * δ)) +
      Ha ^ 2 * δ ^ 3 / (20 * b ^ 2 * L_eff) := by
    have hcoth_pos : 0 < Real.coth (L_0 / Real.sqrt (a * δ)) := by
      rw [Real.coth_eq_cosh_div_sinh]
      exact div_pos (Real.cosh_pos _) (Real.sinh_pos_iff.mpr (by positivity))
    positivity
  refine ⟨⟨hδ_pos, hδ_le_a⟩, hC_pos, hScaleEq, ?_⟩
  rw [hScaleEq]
  unfold fringeInsulatingFloor
  have hLHS_eq : C_geom * (σ * B0 ^ 2 * U * a) * Ha ^ (-(1 : ℝ) / 2) =
      σ * B0 ^ 2 * U * a / (((4 / 3 : ℝ) * L_f + 2 * a * Real.coth (L_0 / a)) / δ) := by
    dsimp [C_geom, δ]
    have h1 : (4 / 3 : ℝ) * L_f + 2 * a * Real.coth (L_0 / a) ≠ 0 := by positivity
    have h2 : A ^ ((1 : ℝ) / 4) * Ha ^ (-(1 : ℝ) / 2) ≠ 0 := by positivity
    dsimp [A] at h2 ⊢
    field_simp
  rw [hLHS_eq]
  exact div_le_div_of_nonneg_left (by positivity) hdenom_pos hdenom_le

end LiquidMetalMHD
