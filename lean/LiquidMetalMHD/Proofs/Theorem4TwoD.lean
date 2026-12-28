-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LiquidMetalMHD.Defs
public import LiquidMetalMHD.Proofs.AnalyticFoundations

/-!
# LiquidMetalMHD.Proofs.Theorem4TwoD — Conditional Instantaneous Modal Bounds and 1D Profile Sharpness (Theorem 4)

Proves conditional instantaneous modal bounds and 1D vertical-profile sharpness drawn from
**Theorem 4 (`thm:twod`)** of version 1 of the paper (space-time 3D velocity fields and 3D
asymptotic `Ha → ∞` kinematic sharpness sequences remain open in Lean):
- **Part (a):** Conditional instantaneous modal slicewise (`1/2`) and volume-averaged (`1/π`)
  crushing bounds given `CrushingModalSnapshot`, plus exact 1D profile integrals
  (`cosine_profile_exact_integrals`, `sinh_profile_exact_integrals`) and 1D profile sharpness
  (`theorem4_part_a_sharpness`) via `g_α(u) = sinh(α u) / sinh(α H)` (asymptotic `1/2` for
  every `ε ∈ (0, 1)`) and `w(z) = cos(π z / (2 H))` (exact `1/π`) on `CrushingModalSnapshot Unit`.
- **Part (b):** Conditional instantaneous modal global `O(Ha⁻¹)` and macroscale (`|k_h| ≤ K`)
  `O(Ha⁻²)` bounds on `wSq + uPolSq + uTorSq + uMeanSq` given `NoSlip2DizationSnapshot` (no
  orthogonal velocity decomposition is a field; poloidal term is not truncated at `K`).
-/

@[expose] public section

noncomputable section

namespace LiquidMetalMHD

open MeasureTheory Filter Set Topology
open scoped BigOperators

/-! ## Part (a): Conditional Instantaneous Modal Crushing Bounds and 1D Profile Sharpness -/

/-- Modewise AM–GM inequality underlying the slicewise `1/2` crushing bound (`eq:t4_crush`). -/
lemma crushing_mode_slice {H μ σ B0 θ k wSupSq wVolSq dwVolSq : ℝ}
    (hH : 0 < H) (hμ : 0 < μ) (hσ : 0 < σ) (hB0 : 0 < B0) (hcos : 0 < Real.cos θ)
    (hk : 0 < k) (hwVol : 0 ≤ wVolSq) (hdwVol : 0 ≤ dwVolSq)
    (hFTC : wSupSq ≤ 2 * H * Real.sqrt (wVolSq * dwVolSq)) :
    wSupSq ≤ (H / (Real.sqrt (μ * σ) * B0 * Real.cos θ)) *
      (μ * k ^ 2 * wVolSq + (σ * B0 ^ 2 * Real.cos θ ^ 2 / k ^ 2) * dwVolSq) := by
  have hA_nn : 0 ≤ μ * k ^ 2 * wVolSq := by positivity
  have hB_nn : 0 ≤ (σ * B0 ^ 2 * Real.cos θ ^ 2 / k ^ 2) * dwVolSq := by positivity
  have hamgm : 2 * Real.sqrt ((μ * k ^ 2 * wVolSq) *
      ((σ * B0 ^ 2 * Real.cos θ ^ 2 / k ^ 2) * dwVolSq)) ≤
      μ * k ^ 2 * wVolSq + (σ * B0 ^ 2 * Real.cos θ ^ 2 / k ^ 2) * dwVolSq := by
    have hsq : 0 ≤ (Real.sqrt (μ * k ^ 2 * wVolSq) -
        Real.sqrt ((σ * B0 ^ 2 * Real.cos θ ^ 2 / k ^ 2) * dwVolSq)) ^ 2 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn,
      mul_assoc (2 : ℝ), ← Real.sqrt_mul hA_nn] at hsq
    linarith
  have hprod : (μ * k ^ 2 * wVolSq) * ((σ * B0 ^ 2 * Real.cos θ ^ 2 / k ^ 2) * dwVolSq) =
      (Real.sqrt (μ * σ) * B0 * Real.cos θ) ^ 2 * (wVolSq * dwVolSq) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk.ne'
    field_simp
  rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hamgm
  have hdenom : 0 < Real.sqrt (μ * σ) * B0 * Real.cos θ := by positivity
  have h1 : Real.sqrt (μ * σ) * B0 * Real.cos θ * wSupSq ≤
      H * (2 * (Real.sqrt (μ * σ) * B0 * Real.cos θ * Real.sqrt (wVolSq * dwVolSq))) := by
    have := mul_le_mul_of_nonneg_left hFTC hdenom.le
    linarith
  have h2 : H * (2 * (Real.sqrt (μ * σ) * B0 * Real.cos θ * Real.sqrt (wVolSq * dwVolSq))) ≤
      H * (μ * k ^ 2 * wVolSq + (σ * B0 ^ 2 * Real.cos θ ^ 2 / k ^ 2) * dwVolSq) :=
    mul_le_mul_of_nonneg_left hamgm hH.le
  rw [div_mul_eq_mul_div, le_div_iff₀ hdenom]
  linarith

/-- Modewise AM–GM + 1D Poincaré inequality underlying the volume-averaged `1/π` bound (`eq:t4_vol`). -/
lemma crushing_mode_vol {H μ σ B0 θ k wVolSq dwVolSq : ℝ}
    (hH : 0 < H) (hμ : 0 < μ) (hσ : 0 < σ) (hB0 : 0 < B0) (hcos : 0 < Real.cos θ)
    (hk : 0 < k) (hwVol : 0 ≤ wVolSq)
    (hPoinc : (Real.pi ^ 2 / (4 * H ^ 2)) * wVolSq ≤ dwVolSq) :
    wVolSq ≤ (H / (Real.pi * Real.sqrt (μ * σ) * B0 * Real.cos θ)) *
      (μ * k ^ 2 * wVolSq + (σ * B0 ^ 2 * Real.cos θ ^ 2 / k ^ 2) * dwVolSq) := by
  have hcoeff : (Real.pi * Real.sqrt (μ * σ) * B0 * Real.cos θ) / H ≤
      μ * k ^ 2 + (σ * B0 ^ 2 * Real.cos θ ^ 2 / k ^ 2) * (Real.pi ^ 2 / (4 * H ^ 2)) := by
    have hsq : 0 ≤ (Real.sqrt μ * k -
        (Real.sqrt σ * B0 * Real.cos θ / k) * (Real.pi / (2 * H))) ^ 2 := sq_nonneg _
    rw [sub_sq, mul_pow, Real.sq_sqrt hμ.le, mul_pow, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt hσ.le, div_pow, mul_pow] at hsq
    have hcross : 2 * (Real.sqrt μ * k) * ((Real.sqrt σ * B0 * Real.cos θ / k) * (Real.pi / (2 * H))) =
        (Real.pi * Real.sqrt (μ * σ) * B0 * Real.cos θ) / H := by
      rw [Real.sqrt_mul hμ.le]
      have hk_ne : k ≠ 0 := hk.ne'
      have hH_ne : H ≠ 0 := hH.ne'
      field_simp
    have h4 : (2 : ℝ) ^ 2 * H ^ 2 = 4 * H ^ 2 := by ring
    rw [hcross, h4] at hsq
    linarith
  have h1 : (Real.pi * Real.sqrt (μ * σ) * B0 * Real.cos θ / H) * wVolSq ≤
      μ * k ^ 2 * wVolSq + (σ * B0 ^ 2 * Real.cos θ ^ 2 / k ^ 2) * dwVolSq := by
    have hle := mul_le_mul_of_nonneg_right hcoeff hwVol
    have hP : (σ * B0 ^ 2 * Real.cos θ ^ 2 / k ^ 2) * ((Real.pi ^ 2 / (4 * H ^ 2)) * wVolSq) ≤
        (σ * B0 ^ 2 * Real.cos θ ^ 2 / k ^ 2) * dwVolSq :=
      mul_le_mul_of_nonneg_left hPoinc (by positivity)
    linarith
  have hdenom : 0 < Real.pi * Real.sqrt (μ * σ) * B0 * Real.cos θ := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hdenom]
  have hHne : H ≠ 0 := hH.ne'
  have hmul := mul_le_mul_of_nonneg_left h1 hH.le
  have hL : H * (Real.pi * Real.sqrt (μ * σ) * B0 * Real.cos θ / H * wVolSq) =
      wVolSq * (Real.pi * Real.sqrt (μ * σ) * B0 * Real.cos θ) := by
    field_simp
  linarith

/-- **Theorem 4(a) (`thm:twod`(a), `eq:t4_crush` & `eq:t4_vol`) — Conditional instantaneous modal bounds:**
given `S : CrushingModalSnapshot ι`, proves the slicewise (`1/2`) and volume-averaged (`1/π`)
modal crushing inequalities (without space-time velocity fields). -/
theorem theorem4_part_a_vertical_crushing {ι : Type*} (S : CrushingModalSnapshot ι) :
    let Ha := S.B0 * S.H * Real.sqrt (S.σ / S.μ)
    (∑' i, S.wSupSq i) ≤ (S.H ^ 2 / (S.μ * Ha * Real.cos S.θ)) * S.ε_inst ∧
    (∑' i, S.wVolSq i) ≤ (S.H ^ 2 / (Real.pi * S.μ * Ha * Real.cos S.θ)) * S.ε_inst := by
  intro Ha
  have hH := S.hH; have hμ := S.hμ; have hσ := S.hσ; have hB0 := S.hB0
  have hcos : 0 < Real.cos S.θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [S.hθ.1, Real.pi_pos], S.hθ.2⟩
  have hHa_eq : S.μ * Ha = S.H * Real.sqrt (S.μ * S.σ) * S.B0 := by
    dsimp [Ha]
    rw [Real.sqrt_div hσ.le, Real.sqrt_mul hμ.le]
    have hμ_sq : Real.sqrt S.μ * Real.sqrt S.μ = S.μ := Real.mul_self_sqrt hμ.le
    have hμ_ne : Real.sqrt S.μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
    have h1 : S.μ * (S.B0 * S.H * (Real.sqrt S.σ / Real.sqrt S.μ)) =
        S.H * (Real.sqrt S.μ * Real.sqrt S.σ) * S.B0 := by
      field_simp; nlinarith [hμ_sq]
    exact h1
  have hcoef1 : S.H ^ 2 / (S.μ * Ha * Real.cos S.θ) =
      S.H / (Real.sqrt (S.μ * S.σ) * S.B0 * Real.cos S.θ) := by
    rw [hHa_eq]
    have hHne : S.H ≠ 0 := S.hH.ne'
    have hd : Real.sqrt (S.μ * S.σ) * S.B0 * Real.cos S.θ ≠ 0 := by positivity
    field_simp
  have hcoef2 : S.H ^ 2 / (Real.pi * S.μ * Ha * Real.cos S.θ) =
      S.H / (Real.pi * Real.sqrt (S.μ * S.σ) * S.B0 * Real.cos S.θ) := by
    rw [show Real.pi * S.μ * Ha * Real.cos S.θ = Real.pi * (S.μ * Ha) * Real.cos S.θ by ring, hHa_eq]
    have hHne : S.H ≠ 0 := S.hH.ne'
    have hd : Real.pi * Real.sqrt (S.μ * S.σ) * S.B0 * Real.cos S.θ ≠ 0 := by positivity
    field_simp
  rw [hcoef1, hcoef2]
  constructor
  · have hterm : ∀ i, S.wSupSq i ≤
        (S.H / (Real.sqrt (S.μ * S.σ) * S.B0 * Real.cos S.θ)) *
          (S.μ * S.k i ^ 2 * S.wVolSq i + (S.σ * S.B0 ^ 2 * Real.cos S.θ ^ 2 / S.k i ^ 2) * S.dwVolSq i) :=
      fun i => crushing_mode_slice S.hH S.hμ S.hσ S.hB0 hcos (S.hk i) (S.hwVolSq i) (S.hdwVolSq i) (S.hFTC i)
    calc ∑' i, S.wSupSq i
        ≤ ∑' i, (S.H / (Real.sqrt (S.μ * S.σ) * S.B0 * Real.cos S.θ)) *
            (S.μ * S.k i ^ 2 * S.wVolSq i + (S.σ * S.B0 ^ 2 * Real.cos S.θ ^ 2 / S.k i ^ 2) * S.dwVolSq i) :=
          S.hSumSup.tsum_le_tsum hterm (S.hSumDiss.mul_left _)
      _ = (S.H / (Real.sqrt (S.μ * S.σ) * S.B0 * Real.cos S.θ)) *
            ∑' i, (S.μ * S.k i ^ 2 * S.wVolSq i + (S.σ * S.B0 ^ 2 * Real.cos S.θ ^ 2 / S.k i ^ 2) * S.dwVolSq i) :=
          tsum_mul_left
      _ ≤ (S.H / (Real.sqrt (S.μ * S.σ) * S.B0 * Real.cos S.θ)) * S.ε_inst :=
          mul_le_mul_of_nonneg_left S.hDissFloor (by positivity)
  · have hterm : ∀ i, S.wVolSq i ≤
        (S.H / (Real.pi * Real.sqrt (S.μ * S.σ) * S.B0 * Real.cos S.θ)) *
          (S.μ * S.k i ^ 2 * S.wVolSq i + (S.σ * S.B0 ^ 2 * Real.cos S.θ ^ 2 / S.k i ^ 2) * S.dwVolSq i) :=
      fun i => crushing_mode_vol S.hH S.hμ S.hσ S.hB0 hcos (S.hk i) (S.hwVolSq i) (S.hPoincare i)
    calc ∑' i, S.wVolSq i
        ≤ ∑' i, (S.H / (Real.pi * Real.sqrt (S.μ * S.σ) * S.B0 * Real.cos S.θ)) *
            (S.μ * S.k i ^ 2 * S.wVolSq i + (S.σ * S.B0 ^ 2 * Real.cos S.θ ^ 2 / S.k i ^ 2) * S.dwVolSq i) :=
          S.hSumVol.tsum_le_tsum hterm (S.hSumDiss.mul_left _)
      _ = (S.H / (Real.pi * Real.sqrt (S.μ * S.σ) * S.B0 * Real.cos S.θ)) *
            ∑' i, (S.μ * S.k i ^ 2 * S.wVolSq i + (S.σ * S.B0 ^ 2 * Real.cos S.θ ^ 2 / S.k i ^ 2) * S.dwVolSq i) :=
          tsum_mul_left
      _ ≤ (S.H / (Real.pi * Real.sqrt (S.μ * S.σ) * S.B0 * Real.cos S.θ)) * S.ε_inst :=
          mul_le_mul_of_nonneg_left S.hDissFloor (by positivity)

/-- Exact 1D integrals of the smooth cosine vertical profile `w(z) = cos(π z / (2 H))` on `[-H, H]`. -/
lemma cosine_profile_exact_integrals {H : ℝ} (hH : 0 < H) :
    let w : ℝ → ℝ := fun z => Real.cos (Real.pi * z / (2 * H))
    let w' : ℝ → ℝ := fun z => -(Real.pi / (2 * H)) * Real.sin (Real.pi * z / (2 * H))
    w (-H) = 0 ∧ w H = 0 ∧ w 0 = 1 ∧
    (∀ z, HasDerivAt w (w' z) z) ∧
    (∀ z ∈ Icc (-H) H, (w z) ^ 2 ≤ 1) ∧
    (1 / (2 * H)) * (∫ z in (-H)..H, (w z) ^ 2) = 1 / 2 ∧
    (1 / (2 * H)) * (∫ z in (-H)..H, (w' z) ^ 2) = Real.pi ^ 2 / (8 * H ^ 2) := by
  intro w w'
  have hHne : H ≠ 0 := hH.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hw_neg : w (-H) = 0 := by
    dsimp [w]
    rw [show Real.pi * (-H) / (2 * H) = -(Real.pi / 2) by field_simp, Real.cos_neg, Real.cos_pi_div_two]
  have hw_pos : w H = 0 := by
    dsimp [w]
    rw [show Real.pi * H / (2 * H) = Real.pi / 2 by field_simp, Real.cos_pi_div_two]
  have hw_zero : w 0 = 1 := by dsimp [w]; simp
  have hw_deriv : ∀ z, HasDerivAt w (w' z) z := by
    intro z
    have hlin : HasDerivAt (fun t : ℝ => Real.pi * t / (2 * H)) (Real.pi / (2 * H)) z := by
      simpa [mul_div_assoc] using ((hasDerivAt_id z).const_mul Real.pi).div_const (2 * H)
    have hcomp := (Real.hasDerivAt_cos (Real.pi * z / (2 * H))).comp z hlin
    have hcomp' : HasDerivAt w (-(Real.sin (Real.pi * z / (2 * H))) * (Real.pi / (2 * H))) z := by
      simpa [w, Function.comp_def] using hcomp
    exact hcomp'.congr_deriv (by dsimp [w']; ring)
  have hw_le : ∀ z ∈ Icc (-H) H, (w z) ^ 2 ≤ 1 := fun z _ => by
    dsimp [w]; nlinarith [Real.sin_sq_add_cos_sq (Real.pi * z / (2 * H)), sq_nonneg (Real.sin (Real.pi * z / (2 * H)))]
  have hIntW : (∫ z in (-H)..H, (w z) ^ 2) = H := by
    let F : ℝ → ℝ := fun z => z / 2 + (H / (2 * Real.pi)) * Real.sin (Real.pi * z / H)
    have hF : ∀ z ∈ Set.uIcc (-H) H, HasDerivAt F ((w z) ^ 2) z := by
      intro z _
      have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) z := by
        simpa using (hasDerivAt_id z).div_const (2 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ => Real.pi * t / H) (Real.pi / H) z := by
        simpa [mul_div_assoc] using ((hasDerivAt_id z).const_mul Real.pi).div_const H
      have h3 := ((Real.hasDerivAt_sin (Real.pi * z / H)).comp z h2).const_mul (H / (2 * Real.pi))
      have hsum : HasDerivAt F (1 / 2 + H / (2 * Real.pi) * (Real.cos (Real.pi * z / H) * (Real.pi / H))) z := by
        simpa [F, Function.comp_def] using h1.fun_add h3
      refine hsum.congr_deriv ?_
      dsimp [w]
      have hcos2 : Real.cos (Real.pi * z / H) = 2 * Real.cos (Real.pi * z / (2 * H)) ^ 2 - 1 := by
        have harg : Real.pi * z / H = 2 * (Real.pi * z / (2 * H)) := by ring
        rw [harg, Real.cos_two_mul]
      rw [hcos2]
      field_simp
      ring
    have hcont : Continuous (fun z : ℝ => (w z) ^ 2) := by
      dsimp [w]; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _)]
    dsimp [F]
    rw [show Real.pi * H / H = Real.pi by field_simp,
      show Real.pi * (-H) / H = -Real.pi by field_simp,
      Real.sin_neg, Real.sin_pi]
    ring
  have hIntW' : (∫ z in (-H)..H, (w' z) ^ 2) = Real.pi ^ 2 / (4 * H) := by
    let G : ℝ → ℝ := fun z =>
      (Real.pi ^ 2 / (4 * H ^ 2)) * (z / 2 - (H / (2 * Real.pi)) * Real.sin (Real.pi * z / H))
    have hG : ∀ z ∈ Set.uIcc (-H) H, HasDerivAt G ((w' z) ^ 2) z := by
      intro z _
      have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) z := by
        simpa using (hasDerivAt_id z).div_const (2 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ => Real.pi * t / H) (Real.pi / H) z := by
        simpa [mul_div_assoc] using ((hasDerivAt_id z).const_mul Real.pi).div_const H
      have h3 := ((Real.hasDerivAt_sin (Real.pi * z / H)).comp z h2).const_mul (H / (2 * Real.pi))
      have hsub : HasDerivAt G ((Real.pi ^ 2 / (4 * H ^ 2)) *
          (1 / 2 - H / (2 * Real.pi) * (Real.cos (Real.pi * z / H) * (Real.pi / H)))) z := by
        simpa [G, Function.comp_def] using (h1.fun_sub h3).const_mul (Real.pi ^ 2 / (4 * H ^ 2))
      refine hsub.congr_deriv ?_
      dsimp [w']
      have hcos2 : Real.cos (Real.pi * z / H) = 1 - 2 * Real.sin (Real.pi * z / (2 * H)) ^ 2 := by
        have harg : Real.pi * z / H = 2 * (Real.pi * z / (2 * H)) := by ring
        rw [harg, Real.cos_two_mul]
        nlinarith [Real.sin_sq_add_cos_sq (Real.pi * z / (2 * H))]
      rw [hcos2]
      field_simp
      ring
    have hcont : Continuous (fun z : ℝ => (w' z) ^ 2) := by
      dsimp [w']; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hcont.intervalIntegrable _ _)]
    dsimp [G]
    rw [show Real.pi * H / H = Real.pi by field_simp,
      show Real.pi * (-H) / H = -Real.pi by field_simp,
      Real.sin_neg, Real.sin_pi]
    field_simp
    ring
  refine ⟨hw_neg, hw_pos, hw_zero, hw_deriv, hw_le, ?_, ?_⟩
  · rw [hIntW]; field_simp
  · rw [hIntW']; field_simp; ring

/-- Exact 1D integrals on `[0, H]` of the hyperbolic cusp-boundary-layer profile
`g_α(u) = sinh(α u) / sinh(α H)` (`u = H - |z| ∈ [0, H]`, so `g_α(0) = 0` at the walls `z = ±H`
and `g_α(H) = 1` at the midplane `z = 0`). -/
lemma sinh_profile_exact_integrals {H α : ℝ} (hH : 0 < H) (hα : 0 < α) :
    let g : ℝ → ℝ := fun u => Real.sinh (α * u) / Real.sinh (α * H)
    let g' : ℝ → ℝ := fun u => α * Real.cosh (α * u) / Real.sinh (α * H)
    g 0 = 0 ∧ g H = 1 ∧
    (∀ u, HasDerivAt g (g' u) u) ∧
    (∀ u ∈ Icc 0 H, 0 ≤ g u ∧ (g u) ^ 2 ≤ 1) ∧
    (1 / H) * (∫ u in (0 : ℝ)..H, (g u) ^ 2) =
      (Real.sinh (2 * α * H) / (2 * α) - H) / (2 * H * Real.sinh (α * H) ^ 2) ∧
    (1 / H) * (∫ u in (0 : ℝ)..H, (g' u) ^ 2) =
      α ^ 2 * (Real.sinh (2 * α * H) / (2 * α) + H) / (2 * H * Real.sinh (α * H) ^ 2) := by
  intro g g'
  have hHne : H ≠ 0 := hH.ne'
  have hαne : α ≠ 0 := hα.ne'
  have hαH : 0 < α * H := mul_pos hα hH
  have hsh_pos : 0 < Real.sinh (α * H) := Real.sinh_pos_iff.mpr hαH
  have hsh_ne : Real.sinh (α * H) ≠ 0 := hsh_pos.ne'
  have hg0 : g 0 = 0 := by dsimp [g]; simp
  have hgH : g H = 1 := by dsimp [g]; exact div_self hsh_ne
  have hg_deriv : ∀ u, HasDerivAt g (g' u) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ => α * t) α u := by
      simpa using (hasDerivAt_id u).const_mul α
    have h2 := ((Real.hasDerivAt_sinh (α * u)).comp u h1).div_const (Real.sinh (α * H))
    convert h2 using 1
    dsimp [g']; ring
  have hg_bounds : ∀ u ∈ Icc (0 : ℝ) H, 0 ≤ g u ∧ (g u) ^ 2 ≤ 1 := by
    intro u hu
    have h1 : 0 ≤ Real.sinh (α * u) := Real.sinh_nonneg_iff.mpr (mul_nonneg hα.le hu.1)
    have h2 : Real.sinh (α * u) ≤ Real.sinh (α * H) :=
      Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hu.2 hα.le)
    have hg_nn : 0 ≤ g u := div_nonneg h1 hsh_pos.le
    have hg_le1 : g u ≤ 1 := (div_le_one hsh_pos).mpr h2
    exact ⟨hg_nn, by nlinarith⟩
  have hInt0 : (∫ u in (0 : ℝ)..H, (g u) ^ 2) =
      (Real.sinh (2 * α * H) / (2 * α) - H) / (2 * Real.sinh (α * H) ^ 2) := by
    let F : ℝ → ℝ := fun u =>
      (Real.sinh (2 * α * u) / (4 * α) - u / 2) / Real.sinh (α * H) ^ 2
    have hF : ∀ u ∈ Set.uIcc (0 : ℝ) H, HasDerivAt F ((g u) ^ 2) u := by
      intro u _
      have h1 : HasDerivAt (fun t : ℝ => 2 * α * t) (2 * α) u := by
        simpa using (hasDerivAt_id u).const_mul (2 * α)
      have h2 := ((Real.hasDerivAt_sinh (2 * α * u)).comp u h1).div_const (4 * α)
      have h3 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) u := by
        simpa using (hasDerivAt_id u).div_const (2 : ℝ)
      have h4 : HasDerivAt F ((Real.cosh (2 * α * u) * (2 * α) / (4 * α) - 1 / 2) / Real.sinh (α * H) ^ 2) u := by
        simpa [F, Function.comp_def] using (h2.fun_sub h3).div_const (Real.sinh (α * H) ^ 2)
      refine h4.congr_deriv ?_
      dsimp [g]
      have hcosh2 : Real.cosh (2 * α * u) = 2 * Real.sinh (α * u) ^ 2 + 1 := by
        have harg : 2 * α * u = 2 * (α * u) := by ring
        rw [harg, Real.cosh_two_mul]
        nlinarith [Real.cosh_sq_sub_sinh_sq (α * u)]
      rw [hcosh2]
      field_simp
      ring
    have hcont : Continuous (fun u : ℝ => (g u) ^ 2) := by dsimp [g]; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _)]
    dsimp [F]
    simp only [mul_zero, Real.sinh_zero, zero_div, sub_zero]
    field_simp
    ring
  have hInt1 : (∫ u in (0 : ℝ)..H, (g' u) ^ 2) =
      α ^ 2 * (Real.sinh (2 * α * H) / (2 * α) + H) / (2 * Real.sinh (α * H) ^ 2) := by
    let G : ℝ → ℝ := fun u =>
      α ^ 2 * (Real.sinh (2 * α * u) / (4 * α) + u / 2) / Real.sinh (α * H) ^ 2
    have hG : ∀ u ∈ Set.uIcc (0 : ℝ) H, HasDerivAt G ((g' u) ^ 2) u := by
      intro u _
      have h1 : HasDerivAt (fun t : ℝ => 2 * α * t) (2 * α) u := by
        simpa using (hasDerivAt_id u).const_mul (2 * α)
      have h2 := ((Real.hasDerivAt_sinh (2 * α * u)).comp u h1).div_const (4 * α)
      have h3 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) u := by
        simpa using (hasDerivAt_id u).div_const (2 : ℝ)
      have h4 : HasDerivAt G (α ^ 2 * (Real.cosh (2 * α * u) * (2 * α) / (4 * α) + 1 / 2) / Real.sinh (α * H) ^ 2) u := by
        simpa [G, Function.comp_def] using ((h2.fun_add h3).const_mul (α ^ 2)).div_const (Real.sinh (α * H) ^ 2)
      refine h4.congr_deriv ?_
      dsimp [g']
      have hcosh2 : Real.cosh (2 * α * u) = 2 * Real.cosh (α * u) ^ 2 - 1 := by
        have harg : 2 * α * u = 2 * (α * u) := by ring
        rw [harg, Real.cosh_two_mul]
        nlinarith [Real.cosh_sq_sub_sinh_sq (α * u)]
      rw [hcosh2]
      field_simp
      ring
    have hcont : Continuous (fun u : ℝ => (g' u) ^ 2) := by dsimp [g']; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hcont.intervalIntegrable _ _)]
    dsimp [G]
    simp only [mul_zero, Real.sinh_zero, zero_div, add_zero, mul_zero]
    field_simp
    ring
  refine ⟨hg0, hgH, hg_deriv, hg_bounds, ?_, ?_⟩
  · rw [hInt0]; field_simp
  · rw [hInt1]; field_simp

/-- Slicewise asymptotic `1/2` sharpness helper via `g_α(u) = sinh(α u) / sinh(α H)`. -/
private lemma theorem4_part_a_sharpness_slice {H μ σ B0 θ : ℝ}
    (hH : 0 < H) (hμ : 0 < μ) (hσ : 0 < σ) (hB0 : 0 < B0) (hθ : θ ∈ Ico 0 (Real.pi / 2)) :
    let Ha := B0 * H * Real.sqrt (σ / μ)
    ∀ ε ∈ Ioo (0 : ℝ) 1,
      ∃ (α : ℝ) (S : CrushingModalSnapshot Unit),
        0 < α ∧
        S.H = H ∧ S.μ = μ ∧ S.σ = σ ∧ S.B0 = B0 ∧ S.θ = θ ∧ 0 < S.ε_inst ∧
        S.wSupSq () = (Real.sinh (α * H) / Real.sinh (α * H)) ^ 2 ∧
        S.wVolSq () = (1 / H) * (∫ u in (0 : ℝ)..H, (Real.sinh (α * u) / Real.sinh (α * H)) ^ 2) ∧
        S.dwVolSq () = (1 / H) * (∫ u in (0 : ℝ)..H, (α * Real.cosh (α * u) / Real.sinh (α * H)) ^ 2) ∧
        (1 - ε) * ((S.H ^ 2 / (S.μ * Ha * Real.cos S.θ)) * S.ε_inst) ≤ ∑' i, S.wSupSq i := by
  intro Ha ε hε
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hHa_pos : 0 < Ha := by positivity
  have hHa_eq : μ * Ha = H * Real.sqrt (μ * σ) * B0 := by
    dsimp [Ha]
    rw [Real.sqrt_div hσ.le, Real.sqrt_mul hμ.le]
    have hμ_sq : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ.le
    have hμ_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
    field_simp; nlinarith [hμ_sq]
  have htsum_unit : ∀ (f : Unit → ℝ), ∑' i : Unit, f i = f () := fun f => by
    rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  · let x : ℝ := max 2 (Real.log (2 / ε) / 2)
    have hx2 : (2 : ℝ) ≤ x := le_max_left _ _
    have hx_pos : 0 < x := by linarith
    let α : ℝ := x / H
    have hα : 0 < α := div_pos hx_pos hH
    have hαH : α * H = x := div_mul_cancel₀ x hH.ne'
    obtain ⟨_, hgH, _, hg_bounds, hI0, hI1⟩ := sinh_profile_exact_integrals hH hα
    have hW0_le1 : (1 / H) * (∫ u in (0 : ℝ)..H, (Real.sinh (α * u) / Real.sinh (α * H)) ^ 2) ≤ 1 := by
      have hint_le : (∫ u in (0 : ℝ)..H, (Real.sinh (α * u) / Real.sinh (α * H)) ^ 2) ≤
          ∫ _ in (0 : ℝ)..H, (1 : ℝ) := by
        apply intervalIntegral.integral_mono_on hH.le
        · exact (by fun_prop : Continuous fun u => (Real.sinh (α * u) / Real.sinh (α * H)) ^ 2).intervalIntegrable _ _
        · exact continuous_const.intervalIntegrable _ _
        · intro u hu; exact (hg_bounds u hu).2
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hint_le
      have : (1 / H) * H = 1 := by field_simp [hH.ne']
      nlinarith [mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ 1 / H)]
    generalize hW0_def : (1 / H) * (∫ u in (0 : ℝ)..H, (Real.sinh (α * u) / Real.sinh (α * H)) ^ 2) = W0 at hI0 hW0_le1
    generalize hW1_def : (1 / H) * (∫ u in (0 : ℝ)..H, (α * Real.cosh (α * u) / Real.sinh (α * H)) ^ 2) = W1 at hI1
    have hsh_pos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx_pos
    have hch_pos : 0 < Real.cosh x := Real.cosh_pos x
    have hsh_gt_x : x < Real.sinh x := by
      have h2x : 2 * x < Real.exp x - Real.exp (-x) := by
        have h1 : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
          have := Real.sum_le_exp_of_nonneg hx_pos.le 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        have h2 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        nlinarith [hx2]
      rw [Real.sinh_eq]
      linarith
    have hsh2 : Real.sinh (2 * x) = 2 * Real.sinh x * Real.cosh x := Real.sinh_two_mul x
    have hW0_expr : W0 = (Real.sinh x * Real.cosh x - x) / (2 * x * Real.sinh x ^ 2) := by
      rw [hI0]
      have harg2 : 2 * α * H = 2 * x := by linarith [hαH]
      rw [harg2, hαH, hsh2]
      have hHne : H ≠ 0 := hH.ne'
      have hαne : α ≠ 0 := hα.ne'
      have hxne : x ≠ 0 := hx_pos.ne'
      have hshne : Real.sinh x ≠ 0 := hsh_pos.ne'
      have hαdef : α = x / H := rfl
      rw [hαdef]
      field_simp
    have hW1_expr : W1 = x ^ 2 * (Real.sinh x * Real.cosh x + x) / (2 * H ^ 2 * x * Real.sinh x ^ 2) := by
      rw [hI1]
      have harg2 : 2 * α * H = 2 * x := by linarith [hαH]
      rw [harg2, hαH, hsh2]
      have hHne : H ≠ 0 := hH.ne'
      have hαne : α ≠ 0 := hα.ne'
      have hxne : x ≠ 0 := hx_pos.ne'
      have hshne : Real.sinh x ≠ 0 := hsh_pos.ne'
      have hαdef : α = x / H := rfl
      rw [hαdef]
      field_simp
    have hW0_pos : 0 < W0 := by
      rw [hW0_expr]
      have hch1 : 1 ≤ Real.cosh x := Real.one_le_cosh x
      have hnum : 0 < Real.sinh x * Real.cosh x - x := by nlinarith
      positivity
    have hW1_pos : 0 < W1 := by
      rw [hW1_expr]; positivity
    -- Key exact product identity: `4 H² W0 W1 = (sinh² x cosh² x - x²) / sinh⁴ x`.
    have hProd : 4 * H ^ 2 * (W0 * W1) =
        (Real.sinh x ^ 2 * Real.cosh x ^ 2 - x ^ 2) / Real.sinh x ^ 4 := by
      rw [hW0_expr, hW1_expr]
      have hHne : H ≠ 0 := hH.ne'
      have hxne : x ≠ 0 := hx_pos.ne'
      have hshne : Real.sinh x ≠ 0 := hsh_pos.ne'
      field_simp
      ring
    have hProd_ge1 : 1 ≤ 4 * H ^ 2 * (W0 * W1) := by
      rw [hProd, one_le_div (by positivity)]
      have hcs : Real.cosh x ^ 2 = 1 + Real.sinh x ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq x]
      nlinarith [hcs, hsh_gt_x, hsh_pos]
    have hProd_lt_coth : 4 * H ^ 2 * (W0 * W1) < (Real.cosh x / Real.sinh x) ^ 2 := by
      rw [hProd, div_pow]
      have hsh4 : 0 < Real.sinh x ^ 4 := by positivity
      have hrew : Real.cosh x ^ 2 / Real.sinh x ^ 2 =
          (Real.sinh x ^ 2 * Real.cosh x ^ 2) / Real.sinh x ^ 4 := by
        have hshne : Real.sinh x ≠ 0 := hsh_pos.ne'
        field_simp
      rw [hrew]
      exact div_lt_div_of_pos_right (by nlinarith [sq_pos_of_pos hx_pos]) hsh4
    have hPoinc : (Real.pi ^ 2 / (4 * H ^ 2)) * W0 ≤ W1 := by
      rw [hW0_expr, hW1_expr]
      have hpi_le : Real.pi ^ 2 / 4 ≤ x ^ 2 := by
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        nlinarith [Real.pi_pos, hx2]
      have hnum : Real.sinh x * Real.cosh x - x ≤ Real.sinh x * Real.cosh x + x := by linarith
      have hden : 0 < 2 * H ^ 2 * x * Real.sinh x ^ 2 := by positivity
      have hL : (Real.pi ^ 2 / (4 * H ^ 2)) * ((Real.sinh x * Real.cosh x - x) / (2 * x * Real.sinh x ^ 2)) =
          ((Real.pi ^ 2 / 4) * (Real.sinh x * Real.cosh x - x)) / (2 * H ^ 2 * x * Real.sinh x ^ 2) := by
        have hHne : H ≠ 0 := hH.ne'
        have hxne : x ≠ 0 := hx_pos.ne'
        have hshne : Real.sinh x ≠ 0 := hsh_pos.ne'
        field_simp
      rw [hL]
      apply div_le_div_of_nonneg_right _ hden.le
      have hnn : 0 ≤ Real.sinh x * Real.cosh x - x := by
        have hch1 : 1 ≤ Real.cosh x := Real.one_le_cosh x
        nlinarith [hsh_gt_x, hch1, hx_pos]
      exact mul_le_mul hpi_le hnum hnn (sq_nonneg x)
    -- Optimal wavenumber balancing viscous and Joule terms for `(W0, W1)`.
    let kStar : ℝ := Real.sqrt (Real.sqrt (σ / μ) * B0 * Real.cos θ * Real.sqrt (W1 / W0))
    have hkStar : 0 < kStar := Real.sqrt_pos.mpr (by positivity)
    have hkStar_sq : kStar ^ 2 = Real.sqrt (σ / μ) * B0 * Real.cos θ * Real.sqrt (W1 / W0) :=
      Real.sq_sqrt (by positivity)
    have hD_eq : μ * kStar ^ 2 * W0 + (σ * B0 ^ 2 * Real.cos θ ^ 2 / kStar ^ 2) * W1 =
        2 * Real.sqrt (μ * σ) * B0 * Real.cos θ * Real.sqrt (W0 * W1) := by
      have hμ_sq : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ.le
      have hσ_sq : Real.sqrt σ * Real.sqrt σ = σ := Real.mul_self_sqrt hσ.le
      have hW0_sq : Real.sqrt W0 * Real.sqrt W0 = W0 := Real.mul_self_sqrt hW0_pos.le
      have hW1_sq : Real.sqrt W1 * Real.sqrt W1 = W1 := Real.mul_self_sqrt hW1_pos.le
      have hμ_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
      have hσ_ne : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.mpr hσ).ne'
      have hW0_ne : Real.sqrt W0 ≠ 0 := (Real.sqrt_pos.mpr hW0_pos).ne'
      have hW1_ne : Real.sqrt W1 ≠ 0 := (Real.sqrt_pos.mpr hW1_pos).ne'
      have hB_ne : B0 ≠ 0 := hB0.ne'
      have hc_ne : Real.cos θ ≠ 0 := hcos.ne'
      have hT1 : μ * kStar ^ 2 * W0 =
          Real.sqrt (μ * σ) * B0 * Real.cos θ * Real.sqrt (W0 * W1) := by
        rw [hkStar_sq, Real.sqrt_div hσ.le, Real.sqrt_mul hμ.le, Real.sqrt_div hW1_pos.le,
          Real.sqrt_mul hW0_pos.le]
        have hLHS : μ * (Real.sqrt σ / Real.sqrt μ * B0 * Real.cos θ * (Real.sqrt W1 / Real.sqrt W0)) * W0 =
            (μ / Real.sqrt μ) * (W0 / Real.sqrt W0) * Real.sqrt σ * B0 * Real.cos θ * Real.sqrt W1 := by ring
        have h1 : μ / Real.sqrt μ = Real.sqrt μ := by
          rw [div_eq_iff hμ_ne]; exact hμ_sq.symm
        have h2 : W0 / Real.sqrt W0 = Real.sqrt W0 := by
          rw [div_eq_iff hW0_ne]; exact hW0_sq.symm
        rw [hLHS, h1, h2]; ring
      have hT2 : (σ * B0 ^ 2 * Real.cos θ ^ 2 / kStar ^ 2) * W1 =
          Real.sqrt (μ * σ) * B0 * Real.cos θ * Real.sqrt (W0 * W1) := by
        rw [hkStar_sq, Real.sqrt_div hσ.le, Real.sqrt_mul hμ.le, Real.sqrt_div hW1_pos.le,
          Real.sqrt_mul hW0_pos.le]
        have hLHS : σ * B0 ^ 2 * Real.cos θ ^ 2 /
              (Real.sqrt σ / Real.sqrt μ * B0 * Real.cos θ * (Real.sqrt W1 / Real.sqrt W0)) * W1 =
            (σ / Real.sqrt σ) * (W1 / Real.sqrt W1) * Real.sqrt μ * B0 * Real.cos θ * Real.sqrt W0 := by
          field_simp
        have h1 : σ / Real.sqrt σ = Real.sqrt σ := by
          rw [div_eq_iff hσ_ne]; exact hσ_sq.symm
        have h2 : W1 / Real.sqrt W1 = Real.sqrt W1 := by
          rw [div_eq_iff hW1_ne]; exact hW1_sq.symm
        rw [hLHS, h1, h2]; ring
      linarith
    let S : CrushingModalSnapshot Unit :=
      { H := H, μ := μ, σ := σ, B0 := B0, θ := θ,
        hH := hH, hμ := hμ, hσ := hσ, hB0 := hB0, hθ := hθ,
        k := fun _ => kStar, hk := fun _ => hkStar,
        wSupSq := fun _ => 1, hwSupSq := fun _ => zero_le_one,
        wVolSq := fun _ => W0, hwVolSq := fun _ => hW0_pos.le,
        dwVolSq := fun _ => W1, hdwVolSq := fun _ => hW1_pos.le,
        ε_inst := 2 * Real.sqrt (μ * σ) * B0 * Real.cos θ * Real.sqrt (W0 * W1),
        hε := by positivity,
        hVolLeSup := fun _ => hW0_le1,
        hFTC := fun _ => by
          have hsq : (1 : ℝ) ^ 2 ≤ (2 * H * Real.sqrt (W0 * W1)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; linarith [hProd_ge1]
          exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq,
        hPoincare := fun _ => hPoinc,
        hSumSup := hasSum_fintype _ |>.summable,
        hSumVol := hasSum_fintype _ |>.summable,
        hSumDiss := hasSum_fintype _ |>.summable,
        hDissFloor := by
          rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
          exact hD_eq.le }
    refine ⟨α, S, hα, rfl, rfl, rfl, rfl, rfl, by dsimp [S]; positivity, ?_, hW0_def.symm, hW1_def.symm, ?_⟩
    · dsimp [S]; rw [div_self (Real.sinh_pos_iff.mpr (by rw [hαH]; exact hx_pos)).ne', one_pow]
    · rw [htsum_unit]
      dsimp [S]
      have hsimp : (H ^ 2 / (μ * Ha * Real.cos θ)) *
          (2 * Real.sqrt (μ * σ) * B0 * Real.cos θ * Real.sqrt (W0 * W1)) =
          2 * H * Real.sqrt (W0 * W1) := by
        rw [hHa_eq]
        have hHne : H ≠ 0 := hH.ne'
        have hd : Real.sqrt (μ * σ) * B0 * Real.cos θ ≠ 0 := by positivity
        field_simp
      rw [hsimp]
      have h2H_lt : 2 * H * Real.sqrt (W0 * W1) < Real.cosh x / Real.sinh x := by
        have hsq : (2 * H * Real.sqrt (W0 * W1)) ^ 2 < (Real.cosh x / Real.sinh x) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; linarith [hProd_lt_coth]
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
      have htanh_ge : 1 - ε ≤ Real.sinh x / Real.cosh x := by
        have h2x_ge : Real.log (2 / ε) ≤ 2 * x := by
          have : Real.log (2 / ε) / 2 ≤ x := le_max_right _ _
          linarith
        have hexp_ge : 2 / ε ≤ Real.exp (2 * x) := by
          calc 2 / ε = Real.exp (Real.log (2 / ε)) := (Real.exp_log (div_pos two_pos hε.1)).symm
            _ ≤ Real.exp (2 * x) := Real.exp_le_exp.mpr h2x_ge
        have hrew : Real.sinh x / Real.cosh x = (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
          rw [Real.sinh_eq, Real.cosh_eq]
          have h1 : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [two_mul, Real.exp_add]
          have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          have hpos1 : 0 < Real.exp x := Real.exp_pos x
          have hmul := (mul_div_mul_left (Real.exp x - Real.exp (-x)) (Real.exp x + Real.exp (-x)) hpos1.ne').symm
          have hdiv2 : (Real.exp x - Real.exp (-x)) / 2 / ((Real.exp x + Real.exp (-x)) / 2) =
              (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) :=
            div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0) _ _
          rw [hdiv2, hmul, mul_sub, mul_add, h2, ← h1]
        rw [hrew, le_div_iff₀ (by positivity)]
        have h2le : 2 ≤ ε * Real.exp (2 * x) := by
          rwa [div_le_iff₀ hε.1, mul_comm] at hexp_ge
        linarith [hε.1]
      have h1 : (1 - ε) * (Real.cosh x / Real.sinh x) ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_right htanh_ge (div_nonneg hch_pos.le hsh_pos.le)
        have hcancel : (Real.sinh x / Real.cosh x) * (Real.cosh x / Real.sinh x) = 1 := by
          rw [div_mul_div_comm, mul_comm (Real.sinh x) (Real.cosh x),
            div_self (mul_pos hch_pos hsh_pos).ne']
        rwa [hcancel] at hmul
      have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
      exact le_trans (mul_le_mul_of_nonneg_left h2H_lt.le h1ε.le) h1

/-- Volume-averaged exact `1/π` sharpness helper via `w(z) = cos(π z / (2 H))`. -/
private lemma theorem4_part_a_sharpness_vol {H μ σ B0 θ : ℝ}
    (hH : 0 < H) (hμ : 0 < μ) (hσ : 0 < σ) (hB0 : 0 < B0) (hθ : θ ∈ Ico 0 (Real.pi / 2)) :
    let Ha := B0 * H * Real.sqrt (σ / μ)
    ∃ S : CrushingModalSnapshot Unit,
      S.H = H ∧ S.μ = μ ∧ S.σ = σ ∧ S.B0 = B0 ∧ S.θ = θ ∧ 0 < S.ε_inst ∧
      S.wSupSq () = (Real.cos 0) ^ 2 ∧
      S.wVolSq () = (1 / (2 * H)) * (∫ z in (-H)..H, (Real.cos (Real.pi * z / (2 * H))) ^ 2) ∧
      S.dwVolSq () = (1 / (2 * H)) * (∫ z in (-H)..H, (-(Real.pi / (2 * H)) * Real.sin (Real.pi * z / (2 * H))) ^ 2) ∧
      (∑' i, S.wVolSq i) = (S.H ^ 2 / (Real.pi * S.μ * Ha * Real.cos S.θ)) * S.ε_inst := by
  intro Ha
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hHa_pos : 0 < Ha := by positivity
  have hHa_eq : μ * Ha = H * Real.sqrt (μ * σ) * B0 := by
    dsimp [Ha]
    rw [Real.sqrt_div hσ.le, Real.sqrt_mul hμ.le]
    have hμ_sq : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ.le
    have hμ_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
    field_simp; nlinarith [hμ_sq]
  have htsum_unit : ∀ (f : Unit → ℝ), ∑' i : Unit, f i = f () := fun f => by
    rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  · obtain ⟨_, _, _, _, _, hIntW, hIntW'⟩ := cosine_profile_exact_integrals hH
    let kStar : ℝ := Real.sqrt (Real.pi * Real.sqrt (σ / μ) * B0 * Real.cos θ / (2 * H))
    have hkStar : 0 < kStar := Real.sqrt_pos.mpr (by positivity)
    have hkStar_sq : kStar ^ 2 = Real.pi * Real.sqrt (σ / μ) * B0 * Real.cos θ / (2 * H) :=
      Real.sq_sqrt (by positivity)
    have hD : μ * kStar ^ 2 * (1 / 2) +
        (σ * B0 ^ 2 * Real.cos θ ^ 2 / kStar ^ 2) * (Real.pi ^ 2 / (8 * H ^ 2)) =
        Real.pi * Real.sqrt (μ * σ) * B0 * Real.cos θ / (2 * H) := by
      rw [hkStar_sq, Real.sqrt_div hσ.le, Real.sqrt_mul hμ.le]
      have hμ_sq : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ.le
      have hσ_sq : Real.sqrt σ * Real.sqrt σ = σ := Real.mul_self_sqrt hσ.le
      have hμ_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
      have hσ_ne : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.mpr hσ).ne'
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      have hH_ne : H ≠ 0 := hH.ne'
      have hB_ne : B0 ≠ 0 := hB0.ne'
      have hc_ne : Real.cos θ ≠ 0 := hcos.ne'
      field_simp
      nlinarith [hμ_sq, hσ_sq]
    let S : CrushingModalSnapshot Unit :=
      { H := H, μ := μ, σ := σ, B0 := B0, θ := θ,
        hH := hH, hμ := hμ, hσ := hσ, hB0 := hB0, hθ := hθ,
        k := fun _ => kStar, hk := fun _ => hkStar,
        wSupSq := fun _ => 1, hwSupSq := fun _ => zero_le_one,
        wVolSq := fun _ => 1 / 2, hwVolSq := fun _ => by norm_num,
        dwVolSq := fun _ => Real.pi ^ 2 / (8 * H ^ 2), hdwVolSq := fun _ => by positivity,
        ε_inst := Real.pi * Real.sqrt (μ * σ) * B0 * Real.cos θ / (2 * H),
        hε := by positivity,
        hVolLeSup := fun _ => by norm_num,
        hFTC := fun _ => by
          have hprod : (1 / 2 : ℝ) * (Real.pi ^ 2 / (8 * H ^ 2)) = (Real.pi / (4 * H)) ^ 2 := by ring
          rw [hprod, Real.sqrt_sq (by positivity)]
          have hHne : H ≠ 0 := hH.ne'
          have hpi3 : 2 < Real.pi := by linarith [Real.pi_gt_three]
          have : 2 * H * (Real.pi / (4 * H)) = Real.pi / 2 := by field_simp; ring
          linarith,
        hPoincare := fun _ => by ring_nf; exact le_rfl,
        hSumSup := hasSum_fintype _ |>.summable,
        hSumVol := hasSum_fintype _ |>.summable,
        hSumDiss := hasSum_fintype _ |>.summable,
        hDissFloor := by
          rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
          exact hD.le }
    refine ⟨S, rfl, rfl, rfl, rfl, rfl, by dsimp [S]; positivity, by dsimp [S]; simp,
      hIntW.symm, hIntW'.symm, ?_⟩
    rw [htsum_unit]
    dsimp [S]
    rw [show Real.pi * μ * Ha * Real.cos θ = Real.pi * (μ * Ha) * Real.cos θ by ring, hHa_eq]
    have hHne : H ≠ 0 := hH.ne'
    have hd : Real.pi * Real.sqrt (μ * σ) * B0 * Real.cos θ ≠ 0 := by positivity
    field_simp

/-- **Sharpness of the 1D vertical-profile constants `1/2` (slicewise, asymptotic) and `1/π`
(volume-averaged, exact)** in Theorem 4(a), constructed from actual real vertical profiles
`g_α(u) = sinh(α u) / sinh(α H)` (`u = H - |z|`, for every `ε ∈ (0, 1)`) and
`w(z) = cos(π z / (2 H))` with exact Mathlib Lebesgue integrals (and matching
`CrushingModalSnapshot Unit` realizations satisfying `wVolSq ≤ wSupSq`). -/
theorem theorem4_part_a_sharpness {H μ σ B0 θ : ℝ}
    (hH : 0 < H) (hμ : 0 < μ) (hσ : 0 < σ) (hB0 : 0 < B0) (hθ : θ ∈ Ico 0 (Real.pi / 2)) :
    let Ha := B0 * H * Real.sqrt (σ / μ)
    (∀ ε ∈ Ioo (0 : ℝ) 1,
      ∃ (α : ℝ) (S : CrushingModalSnapshot Unit),
        0 < α ∧
        S.H = H ∧ S.μ = μ ∧ S.σ = σ ∧ S.B0 = B0 ∧ S.θ = θ ∧ 0 < S.ε_inst ∧
        S.wSupSq () = (Real.sinh (α * H) / Real.sinh (α * H)) ^ 2 ∧
        S.wVolSq () = (1 / H) * (∫ u in (0 : ℝ)..H, (Real.sinh (α * u) / Real.sinh (α * H)) ^ 2) ∧
        S.dwVolSq () = (1 / H) * (∫ u in (0 : ℝ)..H, (α * Real.cosh (α * u) / Real.sinh (α * H)) ^ 2) ∧
        (1 - ε) * ((S.H ^ 2 / (S.μ * Ha * Real.cos S.θ)) * S.ε_inst) ≤ ∑' i, S.wSupSq i) ∧
    (∃ S : CrushingModalSnapshot Unit,
      S.H = H ∧ S.μ = μ ∧ S.σ = σ ∧ S.B0 = B0 ∧ S.θ = θ ∧ 0 < S.ε_inst ∧
      S.wSupSq () = (Real.cos 0) ^ 2 ∧
      S.wVolSq () = (1 / (2 * H)) * (∫ z in (-H)..H, (Real.cos (Real.pi * z / (2 * H))) ^ 2) ∧
      S.dwVolSq () = (1 / (2 * H)) * (∫ z in (-H)..H, (-(Real.pi / (2 * H)) * Real.sin (Real.pi * z / (2 * H))) ^ 2) ∧
      (∑' i, S.wVolSq i) = (S.H ^ 2 / (Real.pi * S.μ * Ha * Real.cos S.θ)) * S.ε_inst) :=
  ⟨theorem4_part_a_sharpness_slice hH hμ hσ hB0 hθ,
   theorem4_part_a_sharpness_vol hH hμ hσ hB0 hθ⟩

/-! ## Part (b): No-Slip Insulating Vertical-Field 3D-Departure Bounds (`eq:t4_global_3d`, `eq:t4_scale_3d`) -/

/-- Modewise toroidal AM–GM bound: `μ(k² + κ²) + σ B₀² κ² / (k² + κ²) ≥ π μ Ha / H²` for `κ ≥ π / (2 H)`. -/
lemma toroidal_mode_amgm {H μ σ B0 k κ : ℝ}
    (hH : 0 < H) (hμ : 0 < μ) (hσ : 0 < σ) (hB0 : 0 < B0) (hk : 0 < k)
    (hκ : Real.pi / (2 * H) ≤ κ) :
    Real.pi * Real.sqrt (μ * σ) * B0 / H ≤
      μ * (k ^ 2 + κ ^ 2) + σ * B0 ^ 2 * κ ^ 2 / (k ^ 2 + κ ^ 2) := by
  have hκ_pos : 0 < κ := lt_of_lt_of_le (by positivity) hκ
  have hden : 0 < k ^ 2 + κ ^ 2 := by positivity
  have hsq : 0 ≤ (Real.sqrt (μ * (k ^ 2 + κ ^ 2)) -
      Real.sqrt (σ * B0 ^ 2 * κ ^ 2 / (k ^ 2 + κ ^ 2))) ^ 2 := sq_nonneg _
  rw [sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    mul_assoc, ← Real.sqrt_mul (by positivity)] at hsq
  have hprod : μ * (k ^ 2 + κ ^ 2) * (σ * B0 ^ 2 * κ ^ 2 / (k ^ 2 + κ ^ 2)) =
      (Real.sqrt (μ * σ) * B0 * κ) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  rw [hprod, Real.sqrt_sq (by positivity)] at hsq
  have h2κ : Real.pi / H ≤ 2 * κ := by
    have := mul_le_mul_of_nonneg_left hκ (show (0 : ℝ) ≤ 2 by norm_num)
    have h2 : 2 * (Real.pi / (2 * H)) = Real.pi / H := by
      have hHne : H ≠ 0 := hH.ne'; field_simp
    linarith
  have hmul := mul_le_mul_of_nonneg_left h2κ (by positivity : 0 ≤ Real.sqrt (μ * σ) * B0)
  have hL : Real.sqrt (μ * σ) * B0 * (Real.pi / H) = Real.pi * Real.sqrt (μ * σ) * B0 / H := by ring
  linarith

/-- **Theorem 4(b) (`thm:twod`(b), `eq:t4_global_3d` & `eq:t4_scale_3d`) — Conditional instantaneous modal bounds:**
for cutoff `K ≥ 0` and `S : NoSlip2DizationSnapshot ιw ιt`, bounds the sum
`wSq + uPolSq + uTorSq + uMeanSq` of four nonnegative scalar modal allocations (identifying
that sum with the mean-square departure is Step 4.2 of the paper and is not in Lean; the
poloidal term is not truncated at `K`). -/
theorem theorem4_part_b_noslip_2dization {ιw ιt : Type*} (S : NoSlip2DizationSnapshot ιw ιt) :
    let Ha := S.B0 * S.H * Real.sqrt (S.σ / S.μ)
    let wSq := ∑' i, S.wSnap.wVolSq i
    let uTorSq := ∑' i, S.torMode i
    (wSq + S.uPolSq + uTorSq + S.uMeanSq ≤
      (S.H ^ 2 / (S.μ * Ha)) * (1 / Real.pi + 1 / Ha) * S.ε_tot) ∧
    (∀ K : ℝ, 0 ≤ K →
      let wSq_K := ∑' i, if S.wSnap.k i ≤ K then S.wSnap.wVolSq i else 0
      let uTorSq_K := ∑' i, if S.k i ≤ K then S.torMode i else 0
      let ε_J := S.ε_J_pol + S.ε_J_tor + S.ε_J_0
      wSq_K + S.uPolSq + uTorSq_K + S.uMeanSq ≤
        (1 + 4 * S.H ^ 2 * K ^ 2 / Real.pi ^ 2) * (S.H ^ 2 / (S.μ * Ha ^ 2)) * ε_J ∧
      (1 + 4 * S.H ^ 2 * K ^ 2 / Real.pi ^ 2) * (S.H ^ 2 / (S.μ * Ha ^ 2)) * ε_J ≤
        (1 + 4 * S.H ^ 2 * K ^ 2 / Real.pi ^ 2) * (S.H ^ 2 / (S.μ * Ha ^ 2)) * S.ε_tot) := by
  intro Ha wSq uTorSq
  have hH := S.hH; have hμ := S.hμ; have hσ := S.hσ; have hB0 := S.hB0
  have hHa_pos : 0 < Ha := by positivity
  have hHa_sq : S.μ * Ha ^ 2 = S.σ * S.B0 ^ 2 * S.H ^ 2 := by
    dsimp [Ha]
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hσ.le hμ.le)]
    have hμ_ne : S.μ ≠ 0 := hμ.ne'
    field_simp
  have hInvHaSq : S.H ^ 2 / (S.μ * Ha ^ 2) = 1 / (S.σ * S.B0 ^ 2) := by
    rw [hHa_sq]
    have hH2 : S.H ^ 2 ≠ 0 := pow_ne_zero 2 hH.ne'
    have hSB : S.σ * S.B0 ^ 2 ≠ 0 := by positivity
    field_simp
  have hHa_eq : S.μ * Ha = S.H * Real.sqrt (S.μ * S.σ) * S.B0 := by
    dsimp [Ha]
    rw [Real.sqrt_div hσ.le, Real.sqrt_mul hμ.le]
    have hμ_sq : Real.sqrt S.μ * Real.sqrt S.μ = S.μ := Real.mul_self_sqrt hμ.le
    have hμ_ne : Real.sqrt S.μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
    field_simp; nlinarith [hμ_sq]
  have hInvPiHa : S.H ^ 2 / (Real.pi * S.μ * Ha) = S.H / (Real.pi * Real.sqrt (S.μ * S.σ) * S.B0) := by
    rw [show Real.pi * S.μ * Ha = Real.pi * (S.μ * Ha) by ring, hHa_eq]
    have hHne : S.H ≠ 0 := hH.ne'
    have hd : Real.pi * Real.sqrt (S.μ * S.σ) * S.B0 ≠ 0 := by positivity
    field_simp
  -- 1. Vertical velocity `wSq` directly from Theorem 4(a)
  have hwSq_le : wSq ≤ (S.H ^ 2 / (Real.pi * S.μ * Ha)) * S.wSnap.ε_inst := by
    have h4a := (theorem4_part_a_vertical_crushing S.wSnap).2
    rw [S.hwH, S.hwμ, S.hwσ, S.hwB0, S.hwθ, Real.cos_zero, mul_one] at h4a
    exact h4a
  -- 2. Toroidal 3D departure `uTorSq` from modewise AM–GM
  have huTor_le : uTorSq ≤ (S.H ^ 2 / (Real.pi * S.μ * Ha)) * S.ε_tor := by
    rw [hInvPiHa]
    have hterm : ∀ i, S.torMode i ≤
        (S.H / (Real.pi * Real.sqrt (S.μ * S.σ) * S.B0)) *
          ((S.μ * (S.k i ^ 2 + ((S.m i : ℝ) * Real.pi / (2 * S.H)) ^ 2) +
            S.σ * S.B0 ^ 2 * ((S.m i : ℝ) * Real.pi / (2 * S.H)) ^ 2 /
              (S.k i ^ 2 + ((S.m i : ℝ) * Real.pi / (2 * S.H)) ^ 2)) * S.torMode i) := by
      intro i
      have hm1 : (1 : ℝ) ≤ (S.m i : ℝ) := by exact_mod_cast S.hm i
      have hκ : Real.pi / (2 * S.H) ≤ (S.m i : ℝ) * Real.pi / (2 * S.H) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith [Real.pi_pos]
      have ham := toroidal_mode_amgm hH hμ hσ hB0 (S.hk i) hκ
      have h1 := mul_le_mul_of_nonneg_right ham (S.htorMode i)
      have hden : 0 < Real.pi * Real.sqrt (S.μ * S.σ) * S.B0 := by positivity
      have hHne : S.H ≠ 0 := hH.ne'
      rw [div_mul_eq_mul_div, le_div_iff₀ hden]
      have hmul := mul_le_mul_of_nonneg_left h1 hH.le
      have hL : S.H * (Real.pi * Real.sqrt (S.μ * S.σ) * S.B0 / S.H * S.torMode i) =
          S.torMode i * (Real.pi * Real.sqrt (S.μ * S.σ) * S.B0) := by field_simp
      linarith
    calc uTorSq
        ≤ ∑' i, (S.H / (Real.pi * Real.sqrt (S.μ * S.σ) * S.B0)) *
            ((S.μ * (S.k i ^ 2 + ((S.m i : ℝ) * Real.pi / (2 * S.H)) ^ 2) +
              S.σ * S.B0 ^ 2 * ((S.m i : ℝ) * Real.pi / (2 * S.H)) ^ 2 /
                (S.k i ^ 2 + ((S.m i : ℝ) * Real.pi / (2 * S.H)) ^ 2)) * S.torMode i) :=
          S.hSumTor.tsum_le_tsum hterm (S.hSumTorDiss.mul_left _)
      _ = (S.H / (Real.pi * Real.sqrt (S.μ * S.σ) * S.B0)) *
            ∑' i, ((S.μ * (S.k i ^ 2 + ((S.m i : ℝ) * Real.pi / (2 * S.H)) ^ 2) +
              S.σ * S.B0 ^ 2 * ((S.m i : ℝ) * Real.pi / (2 * S.H)) ^ 2 /
                (S.k i ^ 2 + ((S.m i : ℝ) * Real.pi / (2 * S.H)) ^ 2)) * S.torMode i) :=
          tsum_mul_left
      _ ≤ (S.H / (Real.pi * Real.sqrt (S.μ * S.σ) * S.B0)) * S.ε_tor :=
          mul_le_mul_of_nonneg_left S.hTorDiss (by positivity)
  constructor
  · -- Global `O(Ha⁻¹)` bound (`eq:t4_global_3d`)
    have h1 : wSq + uTorSq ≤ (S.H ^ 2 / (Real.pi * S.μ * Ha)) * S.ε_tot := by
      have hsum : wSq + uTorSq ≤ (S.H ^ 2 / (Real.pi * S.μ * Ha)) * (S.wSnap.ε_inst + S.ε_tor) := by
        linarith
      exact le_trans hsum (mul_le_mul_of_nonneg_left S.hAllocTotal (by positivity))
    have h2 : S.uPolSq + S.uMeanSq ≤ (S.H ^ 2 / (S.μ * Ha ^ 2)) * S.ε_tot := by
      rw [S.hPolEq, S.hMeanEq, hInvHaSq]
      have hJ : S.ε_J_pol + S.ε_J_0 ≤ S.ε_tot := by linarith [S.hAllocJoule, S.hε_Jt]
      have := mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ 1 / (S.σ * S.B0 ^ 2))
      linarith
    have hsplit : (S.H ^ 2 / (S.μ * Ha)) * (1 / Real.pi + 1 / Ha) =
        S.H ^ 2 / (Real.pi * S.μ * Ha) + S.H ^ 2 / (S.μ * Ha ^ 2) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hμne : S.μ ≠ 0 := hμ.ne'
      have hHane : Ha ≠ 0 := hHa_pos.ne'
      field_simp
    rw [hsplit]
    linarith
  · -- Macroscale `|k_h| ≤ K` `O(Ha⁻²)` bound (`eq:t4_scale_3d`)
    intro K hK wSq_K uTorSq_K ε_J
    have hC_nn : 0 ≤ (1 + 4 * S.H ^ 2 * K ^ 2 / Real.pi ^ 2) * (S.H ^ 2 / (S.μ * Ha ^ 2)) := by
      positivity
    -- Bound `wSq_K` via 1D Poincaré on modes `k_i ≤ K`
    have hwK_sum : Summable (fun i => if S.wSnap.k i ≤ K then S.wSnap.wVolSq i else 0) :=
      Summable.of_nonneg_of_le (fun i => by split_ifs <;> [exact S.wSnap.hwVolSq i; exact le_rfl])
        (fun i => by split_ifs <;> [exact le_rfl; exact S.wSnap.hwVolSq i]) S.wSnap.hSumVol
    have hwK_le : wSq_K ≤ (4 * S.H ^ 2 * K ^ 2 / Real.pi ^ 2) * (1 / (S.σ * S.B0 ^ 2)) * S.ε_J_pol := by
      have hterm : ∀ i, (if S.wSnap.k i ≤ K then S.wSnap.wVolSq i else 0) ≤
          ((4 * S.H ^ 2 * K ^ 2 / Real.pi ^ 2) * (1 / (S.σ * S.B0 ^ 2))) *
            ((S.σ * S.B0 ^ 2 / S.wSnap.k i ^ 2) * S.wSnap.dwVolSq i) := by
        intro i
        have hdw_nn : 0 ≤ S.wSnap.dwVolSq i := S.wSnap.hdwVolSq i
        split_ifs with hki
        · have hP := S.wSnap.hPoincare i
          rw [S.hwH] at hP
          have hki_pos : 0 < S.wSnap.k i := S.wSnap.hk i
          have hki_sq : S.wSnap.k i ^ 2 ≤ K ^ 2 := sq_le_sq' (by linarith) hki
          have hstep1 : S.wSnap.wVolSq i ≤ (4 * S.H ^ 2 / Real.pi ^ 2) * S.wSnap.dwVolSq i := by
            have hpi2 : 0 < Real.pi ^ 2 := by positivity
            have h4H2 : 0 < 4 * S.H ^ 2 := by positivity
            have hmul := mul_le_mul_of_nonneg_left hP (div_nonneg h4H2.le hpi2.le)
            have hL : (4 * S.H ^ 2 / Real.pi ^ 2) * ((Real.pi ^ 2 / (4 * S.H ^ 2)) * S.wSnap.wVolSq i) =
                S.wSnap.wVolSq i := by field_simp
            linarith
          have hstep2 : 1 ≤ K ^ 2 / S.wSnap.k i ^ 2 := (one_le_div (sq_pos_of_pos hki_pos)).mpr hki_sq
          have hstep3 := mul_le_mul_of_nonneg_left hstep2 (by positivity : 0 ≤ (4 * S.H ^ 2 / Real.pi ^ 2) * S.wSnap.dwVolSq i)
          have hEq : (4 * S.H ^ 2 / Real.pi ^ 2) * S.wSnap.dwVolSq i * (K ^ 2 / S.wSnap.k i ^ 2) =
              ((4 * S.H ^ 2 * K ^ 2 / Real.pi ^ 2) * (1 / (S.σ * S.B0 ^ 2))) *
                ((S.σ * S.B0 ^ 2 / S.wSnap.k i ^ 2) * S.wSnap.dwVolSq i) := by
            have hSB : S.σ * S.B0 ^ 2 ≠ 0 := by positivity
            have hki2 : S.wSnap.k i ^ 2 ≠ 0 := pow_ne_zero 2 hki_pos.ne'
            have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
            field_simp
          linarith
        · positivity
      calc wSq_K
          ≤ ∑' i, ((4 * S.H ^ 2 * K ^ 2 / Real.pi ^ 2) * (1 / (S.σ * S.B0 ^ 2))) *
              ((S.σ * S.B0 ^ 2 / S.wSnap.k i ^ 2) * S.wSnap.dwVolSq i) :=
            hwK_sum.tsum_le_tsum hterm (S.hPolSum.mul_left _)
        _ = ((4 * S.H ^ 2 * K ^ 2 / Real.pi ^ 2) * (1 / (S.σ * S.B0 ^ 2))) *
              ∑' i, (S.σ * S.B0 ^ 2 / S.wSnap.k i ^ 2) * S.wSnap.dwVolSq i := tsum_mul_left
        _ ≤ ((4 * S.H ^ 2 * K ^ 2 / Real.pi ^ 2) * (1 / (S.σ * S.B0 ^ 2))) * S.ε_J_pol :=
            mul_le_mul_of_nonneg_left S.hPolJoule (by positivity)
    -- Bound `uTorSq_K` via `(k² + κ²) / κ² ≤ 1 + 4 H² K² / π²`
    have huTK_sum : Summable (fun i => if S.k i ≤ K then S.torMode i else 0) :=
      Summable.of_nonneg_of_le (fun i => by split_ifs <;> [exact S.htorMode i; exact le_rfl])
        (fun i => by split_ifs <;> [exact le_rfl; exact S.htorMode i]) S.hSumTor
    have huTK_le : uTorSq_K ≤ (1 + 4 * S.H ^ 2 * K ^ 2 / Real.pi ^ 2) * (1 / (S.σ * S.B0 ^ 2)) * S.ε_J_tor := by
      have hterm : ∀ i, (if S.k i ≤ K then S.torMode i else 0) ≤
          ((1 + 4 * S.H ^ 2 * K ^ 2 / Real.pi ^ 2) * (1 / (S.σ * S.B0 ^ 2))) *
            ((S.σ * S.B0 ^ 2 * ((S.m i : ℝ) * Real.pi / (2 * S.H)) ^ 2 /
              (S.k i ^ 2 + ((S.m i : ℝ) * Real.pi / (2 * S.H)) ^ 2)) * S.torMode i) := by
        intro i
        have htm_nn : 0 ≤ S.torMode i := S.htorMode i
        split_ifs with hki
        · set κ := (S.m i : ℝ) * Real.pi / (2 * S.H)
          have hm1 : (1 : ℝ) ≤ (S.m i : ℝ) := by exact_mod_cast S.hm i
          have hκ_ge : Real.pi / (2 * S.H) ≤ κ := by
            dsimp [κ]
            apply div_le_div_of_nonneg_right _ (by positivity)
            nlinarith [Real.pi_pos]
          have hκ_pos : 0 < κ := lt_of_lt_of_le (by positivity) hκ_ge
          have hκ_sq : Real.pi ^ 2 / (4 * S.H ^ 2) ≤ κ ^ 2 := by
            have hnn : 0 ≤ Real.pi / (2 * S.H) := by positivity
            have := sq_le_sq' (by linarith) hκ_ge
            rwa [div_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at this
          have hki_sq : S.k i ^ 2 ≤ K ^ 2 := sq_le_sq' (by linarith [S.hk i]) hki
          have hrat : (S.k i ^ 2 + κ ^ 2) / κ ^ 2 ≤ 1 + 4 * S.H ^ 2 * K ^ 2 / Real.pi ^ 2 := by
            rw [add_div, div_self (pow_ne_zero 2 hκ_pos.ne')]
            have h1 : S.k i ^ 2 / κ ^ 2 ≤ K ^ 2 / (Real.pi ^ 2 / (4 * S.H ^ 2)) :=
              div_le_div₀ (sq_nonneg K) hki_sq (by positivity) hκ_sq
            have h2 : K ^ 2 / (Real.pi ^ 2 / (4 * S.H ^ 2)) = 4 * S.H ^ 2 * K ^ 2 / Real.pi ^ 2 := by
              have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
              have hH2 : S.H ^ 2 ≠ 0 := pow_ne_zero 2 hH.ne'
              field_simp
            linarith
          have hstep := mul_le_mul_of_nonneg_left hrat
            (by positivity : 0 ≤ (κ ^ 2 / (S.k i ^ 2 + κ ^ 2)) * S.torMode i)
          have hL : (κ ^ 2 / (S.k i ^ 2 + κ ^ 2)) * S.torMode i * ((S.k i ^ 2 + κ ^ 2) / κ ^ 2) =
              S.torMode i := by
            have h1 : κ ^ 2 ≠ 0 := pow_ne_zero 2 hκ_pos.ne'
            have h2 : S.k i ^ 2 + κ ^ 2 ≠ 0 := by positivity
            field_simp
          have hR : (κ ^ 2 / (S.k i ^ 2 + κ ^ 2)) * S.torMode i * (1 + 4 * S.H ^ 2 * K ^ 2 / Real.pi ^ 2) =
              ((1 + 4 * S.H ^ 2 * K ^ 2 / Real.pi ^ 2) * (1 / (S.σ * S.B0 ^ 2))) *
                ((S.σ * S.B0 ^ 2 * κ ^ 2 / (S.k i ^ 2 + κ ^ 2)) * S.torMode i) := by
            have hSB : S.σ * S.B0 ^ 2 ≠ 0 := by positivity
            have h2 : S.k i ^ 2 + κ ^ 2 ≠ 0 := by positivity
            have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
            field_simp
          linarith
        · positivity
      calc uTorSq_K
          ≤ ∑' i, ((1 + 4 * S.H ^ 2 * K ^ 2 / Real.pi ^ 2) * (1 / (S.σ * S.B0 ^ 2))) *
              ((S.σ * S.B0 ^ 2 * ((S.m i : ℝ) * Real.pi / (2 * S.H)) ^ 2 /
                (S.k i ^ 2 + ((S.m i : ℝ) * Real.pi / (2 * S.H)) ^ 2)) * S.torMode i) :=
            huTK_sum.tsum_le_tsum hterm (S.hSumTorJoule.mul_left _)
        _ = ((1 + 4 * S.H ^ 2 * K ^ 2 / Real.pi ^ 2) * (1 / (S.σ * S.B0 ^ 2))) *
              ∑' i, (S.σ * S.B0 ^ 2 * ((S.m i : ℝ) * Real.pi / (2 * S.H)) ^ 2 /
                (S.k i ^ 2 + ((S.m i : ℝ) * Real.pi / (2 * S.H)) ^ 2)) * S.torMode i := tsum_mul_left
        _ ≤ ((1 + 4 * S.H ^ 2 * K ^ 2 / Real.pi ^ 2) * (1 / (S.σ * S.B0 ^ 2))) * S.ε_J_tor :=
            mul_le_mul_of_nonneg_left S.hTorJoule (by positivity)
    constructor
    · rw [hInvHaSq, S.hPolEq, S.hMeanEq]
      have hMean_le : (1 / (S.σ * S.B0 ^ 2)) * S.ε_J_0 ≤
          (1 + 4 * S.H ^ 2 * K ^ 2 / Real.pi ^ 2) * (1 / (S.σ * S.B0 ^ 2)) * S.ε_J_0 := by
        have h1 : (1 : ℝ) ≤ 1 + 4 * S.H ^ 2 * K ^ 2 / Real.pi ^ 2 := by
          linarith [show 0 ≤ 4 * S.H ^ 2 * K ^ 2 / Real.pi ^ 2 by positivity]
        nlinarith [show 0 ≤ (1 / (S.σ * S.B0 ^ 2)) * S.ε_J_0 by positivity [S.hε_J0]]
      linarith
    · exact mul_le_mul_of_nonneg_left S.hAllocJoule hC_nn

/-- **Construct a `CrushingModalSnapshot` directly from actual `C¹` complex horizontal Fourier
modes `w_hat : ι → ℝ → ℂ` vanishing at `±H`:** discharges `hVolLeSup`, `hFTC`, and `hPoincare`
automatically from `ftc_trace_sup_sq_le_complex` and `poincare_1d_dirichlet_complex` (in
`AnalyticFoundations.lean`). -/
def mkCrushingModalSnapshotOfC1 {ι : Type*}
    {H μ σ B0 θ : ℝ} (hH : 0 < H) (hμ : 0 < μ) (hσ : 0 < σ) (hB0 : 0 < B0)
    (hθ : θ ∈ Ico 0 (Real.pi / 2))
    (kx k : ι → ℝ) (hk : ∀ i, 0 < k i)
    (w_hat dw_hat : ι → ℝ → ℂ)
    (hw_deriv : ∀ i, ∀ z ∈ Icc (-H) H, HasDerivAt (w_hat i) (dw_hat i z) z)
    (hdw_cont : ∀ i, ContinuousOn (dw_hat i) (Icc (-H) H))
    (hw_negH : ∀ i, w_hat i (-H) = 0) (hw_posH : ∀ i, w_hat i H = 0)
    (ε_inst : ℝ) (hε : 0 ≤ ε_inst)
    (hSumSup : Summable fun i => sSup ((fun z => ‖w_hat i z‖ ^ 2) '' Icc (-H) H))
    (hSumVol : Summable fun i => (1 / (2 * H)) * ∫ z in (-H)..H, ‖w_hat i z‖ ^ 2)
    (hSumDiss : Summable fun i =>
      μ * k i ^ 2 * ((1 / (2 * H)) * ∫ z in (-H)..H, ‖w_hat i z‖ ^ 2) +
        (σ * B0 ^ 2 * (Real.cos θ) ^ 2 / k i ^ 2) *
          ((1 / (2 * H)) * ∫ z in (-H)..H,
            ‖Complex.exp (Complex.I * ((kx i * Real.tan θ * z : ℝ) : ℂ)) *
              (dw_hat i z + Complex.I * ((kx i * Real.tan θ : ℝ) : ℂ) * w_hat i z)‖ ^ 2))
    (hDissFloor :
      (∑' i, (μ * k i ^ 2 * ((1 / (2 * H)) * ∫ z in (-H)..H, ‖w_hat i z‖ ^ 2) +
        (σ * B0 ^ 2 * (Real.cos θ) ^ 2 / k i ^ 2) *
          ((1 / (2 * H)) * ∫ z in (-H)..H,
            ‖Complex.exp (Complex.I * ((kx i * Real.tan θ * z : ℝ) : ℂ)) *
              (dw_hat i z + Complex.I * ((kx i * Real.tan θ : ℝ) : ℂ) * w_hat i z)‖ ^ 2))) ≤ ε_inst) :
    CrushingModalSnapshot ι :=
  let wtilde : ι → ℝ → ℂ := fun i => unimodularGauge (kx i) θ (w_hat i)
  let dwtilde : ι → ℝ → ℂ := fun i z =>
    Complex.exp (Complex.I * ((kx i * Real.tan θ * z : ℝ) : ℂ)) *
      (dw_hat i z + Complex.I * ((kx i * Real.tan θ : ℝ) : ℂ) * w_hat i z)
  have hwtilde_norm : ∀ i z, ‖wtilde i z‖ = ‖w_hat i z‖ := fun i z => by
    dsimp [wtilde, unimodularGauge]
    rw [norm_mul, Complex.norm_exp]; simp [Complex.mul_re]
  have hwtilde_deriv : ∀ i, ∀ z ∈ Icc (-H) H, HasDerivAt (wtilde i) (dwtilde i z) z := fun i z hz => by
    have hlin : HasDerivAt (fun t : ℝ => Complex.I * ((kx i * Real.tan θ * t : ℝ) : ℂ))
        (Complex.I * ((kx i * Real.tan θ : ℝ) : ℂ)) z := by
      have h1 : HasDerivAt (fun t : ℝ => kx i * Real.tan θ * t) (kx i * Real.tan θ) z := by
        simpa using (hasDerivAt_id z).const_mul (kx i * Real.tan θ)
      exact (h1.ofReal_comp).const_mul Complex.I
    convert hlin.cexp.mul (hw_deriv i z hz) using 1
    · ext t; rfl
    · ring
  have hdwtilde_cont : ∀ i, ContinuousOn (dwtilde i) (Icc (-H) H) := fun i => by
    have hw_cont : ContinuousOn (w_hat i) (Icc (-H) H) :=
      fun z hz => (hw_deriv i z hz).continuousAt.continuousWithinAt
    have hexp_cont : Continuous fun z : ℝ => Complex.exp (Complex.I * ((kx i * Real.tan θ * z : ℝ) : ℂ)) := by
      fun_prop
    exact hexp_cont.continuousOn.mul ((hdw_cont i).add (continuousOn_const.mul hw_cont))
  have hwtilde_negH : ∀ i, wtilde i (-H) = 0 := fun i => by
    simp [wtilde, unimodularGauge, hw_negH i]
  have hwtilde_posH : ∀ i, wtilde i H = 0 := fun i => by
    simp [wtilde, unimodularGauge, hw_posH i]
  { H := H, μ := μ, σ := σ, B0 := B0, θ := θ,
    hH := hH, hμ := hμ, hσ := hσ, hB0 := hB0, hθ := hθ,
    k := k, hk := hk,
    wSupSq := fun i => sSup ((fun z => ‖w_hat i z‖ ^ 2) '' Icc (-H) H),
    hwSupSq := fun i => by
      have hftc := ftc_trace_sup_sq_le_complex hH (hwtilde_deriv i) (hdwtilde_cont i)
        (hwtilde_negH i) (hwtilde_posH i)
      have hvol_nn : 0 ≤ (1 / (2 * H)) * ∫ z in (-H)..H, ‖wtilde i z‖ ^ 2 :=
        mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) (fun z _ => sq_nonneg _))
      have heq : ((fun z => ‖w_hat i z‖ ^ 2) '' Icc (-H) H) =
          ((fun z => ‖wtilde i z‖ ^ 2) '' Icc (-H) H) := by
        ext y; simp [hwtilde_norm]
      rw [heq]; exact le_trans hvol_nn hftc.2.2,
    wVolSq := fun i => (1 / (2 * H)) * ∫ z in (-H)..H, ‖w_hat i z‖ ^ 2,
    hwVolSq := fun i =>
      mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) (fun z _ => sq_nonneg _)),
    dwVolSq := fun i => (1 / (2 * H)) * ∫ z in (-H)..H, ‖dwtilde i z‖ ^ 2,
    hdwVolSq := fun i =>
      mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) (fun z _ => sq_nonneg _)),
    ε_inst := ε_inst, hε := hε,
    hVolLeSup := fun i => by
      have hftc := ftc_trace_sup_sq_le_complex hH (hwtilde_deriv i) (hdwtilde_cont i)
        (hwtilde_negH i) (hwtilde_posH i)
      have h1 : (∫ z in (-H)..H, ‖w_hat i z‖ ^ 2) = ∫ z in (-H)..H, ‖wtilde i z‖ ^ 2 := by
        congr 1; ext z; rw [hwtilde_norm]
      have h2 : ((fun z => ‖w_hat i z‖ ^ 2) '' Icc (-H) H) =
          ((fun z => ‖wtilde i z‖ ^ 2) '' Icc (-H) H) := by
        ext y; simp [hwtilde_norm]
      rw [h1, h2]; exact hftc.2.2,
    hFTC := fun i => by
      have hftc := ftc_trace_sup_sq_le_complex hH (hwtilde_deriv i) (hdwtilde_cont i)
        (hwtilde_negH i) (hwtilde_posH i)
      have h1 : (∫ z in (-H)..H, ‖w_hat i z‖ ^ 2) = ∫ z in (-H)..H, ‖wtilde i z‖ ^ 2 := by
        congr 1; ext z; rw [hwtilde_norm]
      have h2 : ((fun z => ‖w_hat i z‖ ^ 2) '' Icc (-H) H) =
          ((fun z => ‖wtilde i z‖ ^ 2) '' Icc (-H) H) := by
        ext y; simp [hwtilde_norm]
      rw [h1, h2]; exact hftc.2.1,
    hPoincare := fun i => by
      have hp := poincare_1d_dirichlet_complex (by linarith : -H < H)
        (hwtilde_deriv i) (hdwtilde_cont i) (hwtilde_negH i) (hwtilde_posH i)
      have h1 : (∫ z in (-H)..H, ‖w_hat i z‖ ^ 2) = ∫ z in (-H)..H, ‖wtilde i z‖ ^ 2 := by
        congr 1; ext z; rw [hwtilde_norm]
      rw [h1]
      have hlen : H - -H = 2 * H := by ring
      rw [hlen, div_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at hp
      have hmul := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 1 / (2 * H))
      linarith,
    hSumSup := hSumSup, hSumVol := hSumVol, hSumDiss := hSumDiss, hDissFloor := hDissFloor }

/-- **Theorem 4(a) directly on `C¹` complex modal profiles vanishing at `±H`:**
discharges `hVolLeSup`, `hFTC`, and `hPoincare` completely using `mkCrushingModalSnapshotOfC1`. -/
theorem theorem4_part_a_C1_modes {ι : Type*}
    {H μ σ B0 θ : ℝ} (hH : 0 < H) (hμ : 0 < μ) (hσ : 0 < σ) (hB0 : 0 < B0)
    (hθ : θ ∈ Ico 0 (Real.pi / 2))
    (kx k : ι → ℝ) (hk : ∀ i, 0 < k i)
    (w_hat dw_hat : ι → ℝ → ℂ)
    (hw_deriv : ∀ i, ∀ z ∈ Icc (-H) H, HasDerivAt (w_hat i) (dw_hat i z) z)
    (hdw_cont : ∀ i, ContinuousOn (dw_hat i) (Icc (-H) H))
    (hw_negH : ∀ i, w_hat i (-H) = 0) (hw_posH : ∀ i, w_hat i H = 0)
    (ε_inst : ℝ) (hε : 0 ≤ ε_inst)
    (hSumSup : Summable fun i => sSup ((fun z => ‖w_hat i z‖ ^ 2) '' Icc (-H) H))
    (hSumVol : Summable fun i => (1 / (2 * H)) * ∫ z in (-H)..H, ‖w_hat i z‖ ^ 2)
    (hSumDiss : Summable fun i =>
      μ * k i ^ 2 * ((1 / (2 * H)) * ∫ z in (-H)..H, ‖w_hat i z‖ ^ 2) +
        (σ * B0 ^ 2 * (Real.cos θ) ^ 2 / k i ^ 2) *
          ((1 / (2 * H)) * ∫ z in (-H)..H,
            ‖Complex.exp (Complex.I * ((kx i * Real.tan θ * z : ℝ) : ℂ)) *
              (dw_hat i z + Complex.I * ((kx i * Real.tan θ : ℝ) : ℂ) * w_hat i z)‖ ^ 2))
    (hDissFloor :
      (∑' i, (μ * k i ^ 2 * ((1 / (2 * H)) * ∫ z in (-H)..H, ‖w_hat i z‖ ^ 2) +
        (σ * B0 ^ 2 * (Real.cos θ) ^ 2 / k i ^ 2) *
          ((1 / (2 * H)) * ∫ z in (-H)..H,
            ‖Complex.exp (Complex.I * ((kx i * Real.tan θ * z : ℝ) : ℂ)) *
              (dw_hat i z + Complex.I * ((kx i * Real.tan θ : ℝ) : ℂ) * w_hat i z)‖ ^ 2))) ≤ ε_inst) :
    let Ha := B0 * H * Real.sqrt (σ / μ)
    (∑' i, sSup ((fun z => ‖w_hat i z‖ ^ 2) '' Icc (-H) H)) ≤
      (H ^ 2 / (μ * Ha * Real.cos θ)) * ε_inst ∧
    (∑' i, (1 / (2 * H)) * ∫ z in (-H)..H, ‖w_hat i z‖ ^ 2) ≤
      (H ^ 2 / (Real.pi * μ * Ha * Real.cos θ)) * ε_inst :=
  theorem4_part_a_vertical_crushing
    (mkCrushingModalSnapshotOfC1 hH hμ hσ hB0 hθ kx k hk w_hat dw_hat hw_deriv hdw_cont
      hw_negH hw_posH ε_inst hε hSumSup hSumVol hSumDiss hDissFloor)

end LiquidMetalMHD
