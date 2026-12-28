-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LiquidMetalMHD.Defs
public import LiquidMetalMHD.Proofs.AnalyticFoundations

/-!
# LiquidMetalMHD.Proofs.Theorem3Friction — Supporting Profile Lemmas and Conditional Theorem 3 Reduction

Proves supporting 1D/analytic lemmas and the conditional reduction for **Theorem 3 (`thm:friction`)**
of version 1 of the paper (full PDE Theorem 3 remains open in Lean):
1. Exponential Hartmann shear bound (`hartmann_shear_exp_bound`, for positive field and height)
   and exact `intervalIntegral` evaluation of explicit profile pieces for `0 < d < 1`
   (`blProfile_exact_integrals`, without a formal identification with `blProfile` or `Qb`).
2. Strict monotonicity of `hartmannM` on `[0, ∞)` and pointwise lower bound `K > 0.89105`
   for `Ha ≥ 0`, `Re > 0`, and `Λ₁ > 1.445795` (evaluated via degree-13 Taylor bounds at
   `1.3900794` and `1.3900795`).
3. Algebraic identities and Joule dominance `f_joule_bl(d) ≤ f_lam` at `d = (K + 1/2)⁻¹`
   for `Re > 0`, `Ha ≥ 0`, `Λ₁ > 1.445795`.
4. Conditional two-sided enclosure, item (i) (`Re ≤ Re_E(Ha) → f_turb = f_lam`), and the
   global quadratic part of item (ii) (`f_turb - f_lam ≤ 14.73 (1 - ϱ)_+²`) for any
   `HartmannChannelFlow V` (which uses the wider bracket `1.445795 < Λ₁ < 1.445798`).
5. Unique nonnegative crossing `Ha_* ∈ (1.3900794, 1.3900795)`, strict global minimization of
   `Re_E Λ₁ Ha` at `Ha_*`, and `K_min = (6 √2 / π²) Re_E Λ₁ Ha_* ≥ 0.8910524 > 0.891052`
   (`hartmann_unique_crossing_and_Kmin`, under the tighter Bessel input `Λ₁ ∈ (1.44579648, 1.44579650)`
   certified separately by `besselJ0_first_zero_bounds`).
6. Large-`Ha` asymptotic of item (ii) (`27 √2 / π² < 3.87`, explicit `Ha ≥ 3000` bound `3.87 (1 - ϱ)_+²`,
   and `Ha → ∞` asymptotic; `theorem3_item_ii_large_Ha`) and item (iii) high-`Re` plateau
   (`4 √2 / π² < 0.5732`, explicit finite-`Re` and `Re / Re_E → ∞` asymptotics;
   `theorem3_item_iii_high_Re_plateau`).
-/

@[expose] public section

noncomputable section

namespace LiquidMetalMHD

open MeasureTheory Filter Set Topology

/-! ## 1. Concrete Profile Properties (`hartmannProfile` and `blProfile`) -/

/-- Elementary exponential upper bound on the laminar Hartmann shear profile (Step 3.3):
for `Ha > 0` and `|z| ≤ H`, `sinh(Ha |z| / H) / cosh Ha < exp (-Ha (1 - |z| / H))`. -/
theorem hartmann_shear_exp_bound {Ha H z : ℝ} (_hHa : 0 < Ha) (_hH : 0 < H) :
    Real.sinh (Ha * |z| / H) / Real.cosh Ha < Real.exp (-(Ha * (1 - |z| / H))) := by
  have hch_pos : 0 < Real.cosh Ha := Real.cosh_pos Ha
  rw [div_lt_iff₀ hch_pos, Real.sinh_eq, Real.cosh_eq]
  set a := Ha * |z| / H
  have h1 : Real.exp (-(Ha * (1 - |z| / H))) * Real.exp Ha = Real.exp a := by
    rw [← Real.exp_add]; congr 1; dsimp [a]; ring
  have h2 : Real.exp (-(Ha * (1 - |z| / H))) * Real.exp (-Ha) = Real.exp (a - 2 * Ha) := by
    rw [← Real.exp_add]; congr 1; dsimp [a]; ring
  have hpos1 : 0 < Real.exp (-a) := Real.exp_pos (-a)
  have hpos2 : 0 < Real.exp (a - 2 * Ha) := Real.exp_pos (a - 2 * Ha)
  have hmul : (Real.exp Ha + Real.exp (-Ha)) / 2 * Real.exp (-(Ha * (1 - |z| / H))) =
      (Real.exp a + Real.exp (a - 2 * Ha)) / 2 := by
    have : (Real.exp Ha + Real.exp (-Ha)) / 2 * Real.exp (-(Ha * (1 - |z| / H))) =
        (Real.exp (-(Ha * (1 - |z| / H))) * Real.exp Ha +
          Real.exp (-(Ha * (1 - |z| / H))) * Real.exp (-Ha)) / 2 := by ring
    rw [this, h1, h2]
  rw [mul_comm (Real.exp (-(Ha * (1 - |z| / H)))), hmul]
  linarith

/-- Exact `intervalIntegral` evaluation of explicit profile pieces on `[0, H]` for `δ = d * H`,
`d ∈ (0, 1)` (without a formal identification with `blProfile` or `Qb`). -/
theorem blProfile_exact_integrals {U_m H d : ℝ} (hH : 0 < H) (hd : d ∈ Ioo (0 : ℝ) 1) :
    let δ := d * H
    let c := U_m / (1 - d / 2)
    -- Bulk velocity `(1/H) ∫₀^H U_δ(z) dz = U_m`
    ((∫ _z in (0 : ℝ)..(H - δ), c) + (∫ z in (H - δ)..H, c * ((H - z) / δ))) / H = U_m ∧
    -- Viscous mean-square gradient `(1/H) ∫₀^H (U_δ'(z))² dz = (U_m / H)² / (d (1 - d/2)²)`
    ((∫ _z in (H - δ)..H, (c / δ) ^ 2)) / H = (U_m / H) ^ 2 * (1 / (d * (1 - d / 2) ^ 2)) ∧
    -- Joule mean-square deviation `(1/H) ∫₀^H (U_δ(z) - U_m)² dz = U_m² (d/3)(1 - 3d/4)/(1 - d/2)²`
    ((∫ _z in (0 : ℝ)..(H - δ), (c - U_m) ^ 2) +
      (∫ z in (H - δ)..H, (c * ((H - z) / δ) - U_m) ^ 2)) / H =
      U_m ^ 2 * ((d / 3) * (1 - 3 * d / 4) / (1 - d / 2) ^ 2) := by
  intro δ c
  have hd0 : 0 < d := hd.1
  have hd1 : d < 1 := hd.2
  have h1md : 1 - d / 2 ≠ 0 := by linarith
  have h2md : 2 - d ≠ 0 := by linarith
  have hHne : H ≠ 0 := hH.ne'
  have hδpos : 0 < δ := mul_pos hd0 hH
  have hδne : δ ≠ 0 := hδpos.ne'
  refine ⟨?_, ?_, ?_⟩
  · -- Bulk velocity integral
    have hI1 : ∫ _z in (0 : ℝ)..(H - δ), c = c * (H - δ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hI2 : ∫ z in (H - δ)..H, c * ((H - z) / δ) = c * δ / 2 := by
      let F : ℝ → ℝ := fun z => -(c / (2 * δ)) * (H - z) ^ 2
      have hF : ∀ z ∈ uIcc (H - δ) H, HasDerivAt F (c * ((H - z) / δ)) z := fun z _ => by
        have h1 : HasDerivAt (fun x : ℝ => H - x) (-1) z := by
          simpa using (hasDerivAt_id z).const_sub H
        have h2 : HasDerivAt (fun x : ℝ => (H - x) ^ 2) (2 * (H - z) ^ 1 * (-1)) z :=
          (hasDerivAt_pow 2 (H - z)).comp z h1
        convert h2.const_mul (-(c / (2 * δ))) using 1; field_simp
      have hcont : Continuous fun z : ℝ => c * ((H - z) / δ) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _)]
      simp only [F, sub_self, zero_pow two_ne_zero, mul_zero, sub_sub_cancel]
      field_simp; ring
    rw [hI1, hI2]
    dsimp [c, δ]
    field_simp [h2md, h1md, hHne]
    ring
  · -- Viscous integral
    rw [intervalIntegral.integral_const, smul_eq_mul]
    dsimp [c, δ]
    field_simp [h2md, h1md, hHne]
    ring
  · -- Joule integral
    have hI1 : ∫ _z in (0 : ℝ)..(H - δ), (c - U_m) ^ 2 = (c - U_m) ^ 2 * (H - δ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hI2 : ∫ z in (H - δ)..H, (c * ((H - z) / δ) - U_m) ^ 2 =
        δ * (c ^ 2 / 3 - c * U_m + U_m ^ 2) := by
      let F : ℝ → ℝ := fun z =>
        -(c ^ 2 / (3 * δ ^ 2)) * (H - z) ^ 3 + (c * U_m / δ) * (H - z) ^ 2 - U_m ^ 2 * (H - z)
      have hF : ∀ z ∈ uIcc (H - δ) H, HasDerivAt F ((c * ((H - z) / δ) - U_m) ^ 2) z := fun z _ => by
        have h1 : HasDerivAt (fun x : ℝ => H - x) (-1) z := by
          simpa using (hasDerivAt_id z).const_sub H
        have ha : HasDerivAt (fun x : ℝ => -(c ^ 2 / (3 * δ ^ 2)) * (H - x) ^ 3)
            (-(c ^ 2 / (3 * δ ^ 2)) * (3 * (H - z) ^ 2 * (-1))) z :=
          ((hasDerivAt_pow 3 (H - z)).comp z h1).const_mul _
        have hb : HasDerivAt (fun x : ℝ => (c * U_m / δ) * (H - x) ^ 2)
            ((c * U_m / δ) * (2 * (H - z) ^ 1 * (-1))) z :=
          ((hasDerivAt_pow 2 (H - z)).comp z h1).const_mul _
        have hc : HasDerivAt (fun x : ℝ => U_m ^ 2 * (H - x)) (U_m ^ 2 * (-1)) z :=
          h1.const_mul _
        convert (ha.add hb).sub hc using 1; field_simp; ring
      have hcont : Continuous fun z : ℝ => (c * ((H - z) / δ) - U_m) ^ 2 := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _)]
      simp only [F, sub_self, zero_pow two_ne_zero, zero_pow (by norm_num : 3 ≠ 0), mul_zero,
        add_zero, sub_sub_cancel]
      field_simp; ring
    rw [hI1, hI2]
    dsimp [c, δ]
    have h1md_rew : 1 - d / 2 = (2 - d) / 2 := by ring
    rw [h1md_rew]
    field_simp [h2md, hHne]
    ring

/-! ## 2. Strict Monotonicity of `hartmannM` and Pointwise Lower Bound `K > 0.89105` -/

lemma tanh_lt_self {x : ℝ} (hx : 0 < x) : Real.tanh x < x := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos x)]
  exact sinh_lt_mul_cosh hx

/-- Auxiliary inequality `2 sinh² x < x² + x sinh x cosh x` for `x > 0` (used to prove
`hartmannM` is strictly increasing on `[0, ∞)`). -/
lemma two_sinh_sq_lt_aux {x : ℝ} (hx : 0 < x) :
    2 * Real.sinh x ^ 2 < x ^ 2 + x * Real.sinh x * Real.cosh x := by
  -- Define `g(t) = t² + (1/2) t sinh(2t) - (cosh(2t) - 1)` = `t² + t sinh t cosh t - 2 sinh² t`.
  let g3 : ℝ → ℝ := fun t => 2 * (2 * t * Real.cosh (2 * t) - Real.sinh (2 * t))
  let g2 : ℝ → ℝ := fun t => 2 + 2 * t * Real.sinh (2 * t) - 2 * Real.cosh (2 * t)
  let g1 : ℝ → ℝ := fun t => 2 * t + t * Real.cosh (2 * t) - (3 / 2 : ℝ) * Real.sinh (2 * t)
  let g0 : ℝ → ℝ := fun t => t ^ 2 + (1 / 2 : ℝ) * t * Real.sinh (2 * t) - (Real.cosh (2 * t) - 1)
  have hg3_pos : ∀ t > 0, 0 < g3 t := fun t ht => by
    dsimp [g3]; linarith [sinh_lt_mul_cosh (by linarith : 0 < 2 * t)]
  have hd2 : ∀ t, HasDerivAt g2 (g3 t) t := fun t => by
    have h2t : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have ha := hasDerivAt_const t (2 : ℝ)
    have hb : HasDerivAt (fun s => 2 * s * Real.sinh (2 * s))
        (2 * Real.sinh (2 * t) + 2 * t * (Real.cosh (2 * t) * 2)) t :=
      h2t.mul ((Real.hasDerivAt_sinh (2 * t)).comp t h2t)
    have hc : HasDerivAt (fun s => 2 * Real.cosh (2 * s)) (2 * (Real.sinh (2 * t) * 2)) t :=
      ((Real.hasDerivAt_cosh (2 * t)).comp t h2t).const_mul 2
    convert (ha.add hb).sub hc using 1; dsimp [g3]; ring
  have hg2_pos : ∀ t > 0, 0 < g2 t := fun t ht => by
    obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope g2 g3 ht
      (fun s _ => (hd2 s).continuousAt.continuousWithinAt) (fun s _ => hd2 s)
    have h0 : g2 0 = 0 := by simp [g2]
    rw [h0, sub_zero, sub_zero] at hce
    have := hg3_pos c hc.1
    rw [hce, lt_div_iff₀ ht] at this
    linarith
  have hd1 : ∀ t, HasDerivAt g1 (g2 t) t := fun t => by
    have h2t : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have ha : HasDerivAt (fun s : ℝ => 2 * s) 2 t := h2t
    have hb : HasDerivAt (fun s => s * Real.cosh (2 * s))
        (1 * Real.cosh (2 * t) + t * (Real.sinh (2 * t) * 2)) t :=
      (hasDerivAt_id t).mul ((Real.hasDerivAt_cosh (2 * t)).comp t h2t)
    have hc : HasDerivAt (fun s => (3 / 2 : ℝ) * Real.sinh (2 * s))
        ((3 / 2 : ℝ) * (Real.cosh (2 * t) * 2)) t :=
      ((Real.hasDerivAt_sinh (2 * t)).comp t h2t).const_mul (3 / 2 : ℝ)
    convert (ha.add hb).sub hc using 1; dsimp [g2]; ring
  have hg1_pos : ∀ t > 0, 0 < g1 t := fun t ht => by
    obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope g1 g2 ht
      (fun s _ => (hd1 s).continuousAt.continuousWithinAt) (fun s _ => hd1 s)
    have h0 : g1 0 = 0 := by simp [g1]
    rw [h0, sub_zero, sub_zero] at hce
    have := hg2_pos c hc.1
    rw [hce, lt_div_iff₀ ht] at this
    linarith
  have hd0 : ∀ t, HasDerivAt g0 (g1 t) t := fun t => by
    have h2t : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have ha : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t ^ 1) t := hasDerivAt_pow 2 t
    have hb : HasDerivAt (fun s => (1 / 2 : ℝ) * s * Real.sinh (2 * s))
        (((1 / 2 : ℝ) * 1) * Real.sinh (2 * t) + ((1 / 2 : ℝ) * t) * (Real.cosh (2 * t) * 2)) t :=
      ((hasDerivAt_id t).const_mul (1 / 2 : ℝ)).mul ((Real.hasDerivAt_sinh (2 * t)).comp t h2t)
    have hc : HasDerivAt (fun s => Real.cosh (2 * s) - 1) (Real.sinh (2 * t) * 2) t :=
      ((Real.hasDerivAt_cosh (2 * t)).comp t h2t).sub_const 1
    convert (ha.add hb).sub hc using 1; dsimp [g1]; ring
  have hg0_pos : 0 < g0 x := by
    obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope g0 g1 hx
      (fun s _ => (hd0 s).continuousAt.continuousWithinAt) (fun s _ => hd0 s)
    have h0 : g0 0 = 0 := by simp [g0]
    rw [h0, sub_zero, sub_zero] at hce
    have := hg1_pos c hc.1
    rw [hce, lt_div_iff₀ hx] at this
    linarith
  have h2sh : Real.sinh (2 * x) = 2 * Real.sinh x * Real.cosh x := Real.sinh_two_mul x
  have h2ch : Real.cosh (2 * x) - 1 = 2 * Real.sinh x ^ 2 := by
    have h1 := Real.cosh_two_mul x
    have h2 := Real.cosh_sq_sub_sinh_sq x
    linarith
  dsimp [g0] at hg0_pos
  rw [h2sh, h2ch] at hg0_pos
  linarith

/-- `3 < hartmannM x` for all `x > 0` (i.e., `x³ < 3 (x - tanh x) / ...`, equivalently
`x² sinh x > 3 (x cosh x - sinh x)`). -/
lemma three_lt_hartmannM {x : ℝ} (hx : 0 < x) : 3 < hartmannM x := by
  simp only [hartmannM, hx.ne', ↓reduceIte]
  have hden : 0 < x - Real.tanh x := sub_pos.mpr (tanh_lt_self hx)
  rw [lt_div_iff₀ hden, Real.tanh_eq_sinh_div_cosh]
  have hch : 0 < Real.cosh x := Real.cosh_pos x
  -- Show `3 (x cosh x - sinh x) < x² sinh x` via 3 derivatives of `h(t) = (t² + 3) sinh t - 3 t cosh t`.
  let h : ℝ → ℝ := fun t => (t ^ 2 + 3) * Real.sinh t - 3 * t * Real.cosh t
  let h1 : ℝ → ℝ := fun t => t ^ 2 * Real.cosh t - t * Real.sinh t
  have hd : ∀ t, HasDerivAt h (h1 t) t := fun t => by
    have ha : HasDerivAt (fun s : ℝ => (s ^ 2 + 3) * Real.sinh s)
        ((2 * t ^ 1) * Real.sinh t + (t ^ 2 + 3) * Real.cosh t) t :=
      ((hasDerivAt_pow 2 t).add_const 3).mul (Real.hasDerivAt_sinh t)
    have hb : HasDerivAt (fun s : ℝ => 3 * s * Real.cosh s)
        ((3 * 1) * Real.cosh t + (3 * t) * Real.sinh t) t :=
      ((hasDerivAt_id t).const_mul 3).mul (Real.hasDerivAt_cosh t)
    convert ha.sub hb using 1; dsimp [h1]; ring
  have hh1_pos : ∀ t > 0, 0 < h1 t := fun t ht => by
    dsimp [h1]; nlinarith [sinh_lt_mul_cosh ht]
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope h h1 hx
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => hd s)
  have hh0 : h 0 = 0 := by simp [h]
  rw [hh0, sub_zero, sub_zero] at hce
  have hcpos := hh1_pos c hc.1
  rw [hce, lt_div_iff₀ hx] at hcpos
  have hpos : 0 < (x ^ 2 + 3) * Real.sinh x - 3 * x * Real.cosh x := by simpa [h] using hcpos
  have hdiv : 3 * (x - Real.sinh x / Real.cosh x) = (3 * x * Real.cosh x - 3 * Real.sinh x) / Real.cosh x := by
    field_simp [hch.ne']
  have hR : x ^ 2 * (Real.sinh x / Real.cosh x) = (x ^ 2 * Real.sinh x) / Real.cosh x := by ring
  rw [hdiv, hR]
  exact div_lt_div_of_pos_right (by linarith) hch

/-- **`hartmannM` is strictly increasing on `[0, ∞)` (Step 3.4).** -/
theorem hartmannM_strictMonoOn : StrictMonoOn hartmannM (Ici 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [hartmannM, ↓reduceIte]
    exact three_lt_hartmannM hab
  · have hb_pos : 0 < b := lt_trans ha_pos hab
    -- Show `1 / hartmannM` is strictly decreasing on `(0, ∞)`
    have hinv : (fun t => (t * Real.cosh t - Real.sinh t) / (t ^ 2 * Real.sinh t)) b <
        (fun t => (t * Real.cosh t - Real.sinh t) / (t ^ 2 * Real.sinh t)) a := by
      have hf : ∀ t ∈ Icc a b,
          HasDerivAt (fun s => (s * Real.cosh s - Real.sinh s) / (s ^ 2 * Real.sinh s))
            ((2 * Real.sinh t ^ 2 - t ^ 2 - t * Real.sinh t * Real.cosh t) /
              (t ^ 3 * Real.sinh t ^ 2)) t := fun t ht => by
        have ht0 : 0 < t := lt_of_lt_of_le ha_pos ht.1
        have hsh : Real.sinh t ≠ 0 := (Real.sinh_pos_iff.mpr ht0).ne'
        have hden : t ^ 2 * Real.sinh t ≠ 0 := by positivity
        have hnum : HasDerivAt (fun s => s * Real.cosh s - Real.sinh s) (t * Real.sinh t) t := by
          have := ((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)
          convert this using 1
          · ext s; simp
          · simp
        have hden_d : HasDerivAt (fun s => s ^ 2 * Real.sinh s)
            (2 * t * Real.sinh t + t ^ 2 * Real.cosh t) t := by
          have := (hasDerivAt_pow 2 t).mul (Real.hasDerivAt_sinh t)
          convert this using 1; ring
        have hq := hnum.div hden_d hden
        convert hq using 1
        have hpy : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
        have htne : t ≠ 0 := ht0.ne'
        field_simp
        nlinarith [hpy]
      obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope
        (fun s => (s * Real.cosh s - Real.sinh s) / (s ^ 2 * Real.sinh s))
        (fun t => (2 * Real.sinh t ^ 2 - t ^ 2 - t * Real.sinh t * Real.cosh t) /
          (t ^ 3 * Real.sinh t ^ 2)) hab
        (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
        (fun t ht => hf t ⟨ht.1.le, ht.2.le⟩)
      have hc0 : 0 < c := lt_trans ha_pos hc.1
      have hneg : (2 * Real.sinh c ^ 2 - c ^ 2 - c * Real.sinh c * Real.cosh c) /
          (c ^ 3 * Real.sinh c ^ 2) < 0 :=
        div_neg_of_neg_of_pos (by linarith [two_sinh_sq_lt_aux hc0])
          (by positivity [Real.sinh_pos_iff.mpr hc0])
      rw [hce, div_lt_iff₀ (sub_pos.mpr hab), zero_mul] at hneg
      linarith
    have hM_inv : ∀ t > 0, (hartmannM t)⁻¹ = (t * Real.cosh t - Real.sinh t) / (t ^ 2 * Real.sinh t) := by
      intro t ht
      simp only [hartmannM, ht.ne', ↓reduceIte, Real.tanh_eq_sinh_div_cosh]
      have hch : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
      have hsh : Real.sinh t ≠ 0 := (Real.sinh_pos_iff.mpr ht).ne'
      have htne : t ≠ 0 := ht.ne'
      field_simp
    have hMa : 0 < hartmannM a := lt_trans (by norm_num) (three_lt_hartmannM ha_pos)
    have hMb : 0 < hartmannM b := lt_trans (by norm_num) (three_lt_hartmannM hb_pos)
    dsimp only at hinv
    rw [← hM_inv a ha_pos, ← hM_inv b hb_pos] at hinv
    exact (inv_lt_inv₀ hMb hMa).mp hinv

lemma hartmannM_ge_three {Ha : ℝ} (hHa : 0 ≤ Ha) : 3 ≤ hartmannM Ha := by
  rcases eq_or_lt_of_le hHa with rfl | hpos
  · simp [hartmannM]
  · exact (three_lt_hartmannM hpos).le

/-- `Ha ↦ Ha - tanh Ha` is strictly increasing on `[0, ∞)`. -/
lemma sub_tanh_strictMonoOn : StrictMonoOn (fun x => x - Real.tanh x) (Ici 0) := by
  intro a ha b hb hab
  have hf : ∀ t ∈ Icc a b, HasDerivAt (fun s => s - Real.tanh s) (1 - 1 / Real.cosh t ^ 2) t := by
    intro t _
    have hch : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    have htanh : HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := by
      have hrew : Real.tanh = fun s => Real.sinh s / Real.cosh s := funext Real.tanh_eq_sinh_div_cosh
      rw [hrew]
      have hq := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hch
      convert hq using 1
      have hpy : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
      field_simp; linarith
    exact (hasDerivAt_id t).sub htanh
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun s => s - Real.tanh s)
    (fun t => 1 - 1 / Real.cosh t ^ 2) hab
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => hf t ⟨ht.1.le, ht.2.le⟩)
  have hc0 : 0 < c := lt_of_le_of_lt ha hc.1
  have hch_gt : 1 < Real.cosh c := by
    have hpy := Real.cosh_sq_sub_sinh_sq c
    have hsh : 0 < Real.sinh c := Real.sinh_pos_iff.mpr hc0
    nlinarith [Real.cosh_pos c]
  have hpos : 0 < 1 - 1 / Real.cosh c ^ 2 := by
    rw [sub_pos, div_lt_one (sq_pos_of_pos (Real.cosh_pos c))]
    nlinarith
  rw [hce, lt_div_iff₀ (sub_pos.mpr hab), zero_mul] at hpos
  linarith

/-- Certified rational bounds on `Real.exp x` via degree-13 Taylor remainder for `x ∈ [0, 3]`. -/
lemma exp_bounds_on_0_3 {x : ℝ} (hx0 : 0 ≤ x) (hx3 : x ≤ 3) :
    (∑ k ∈ Finset.range 13, x ^ k / (Nat.factorial k : ℝ)) ≤ Real.exp x ∧
    Real.exp x ≤ (∑ k ∈ Finset.range 13, x ^ k / (Nat.factorial k : ℝ)) +
      x ^ 13 / (Nat.factorial 13 : ℝ) * (13 / 10 : ℝ) := by
  have h1 : (∑ k ∈ Finset.range 13, x ^ k / (Nat.factorial k : ℝ)) ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg hx0 13
  refine ⟨h1, ?_⟩
  have htail : Real.exp x - ∑ k ∈ Finset.range 13, x ^ k / (Nat.factorial k : ℝ) ≤
      x ^ 13 / (Nat.factorial 13 : ℝ) * (13 / 10 : ℝ) := by
    have hsum : HasSum (fun k : ℕ => x ^ k / (Nat.factorial k : ℝ)) (Real.exp x) := by
      simp [Real.exp_eq_exp_ℝ, NormedSpace.expSeries_div_hasSum_exp]
    have hEq := hsum.summable.sum_add_tsum_nat_add 13
    rw [hsum.tsum_eq] at hEq
    have hrem : Real.exp x - ∑ k ∈ Finset.range 13, x ^ k / (Nat.factorial k : ℝ) =
        ∑' k : ℕ, x ^ (k + 13) / (Nat.factorial (k + 13) : ℝ) := by linarith
    rw [hrem]
    have hgeom : ∀ k : ℕ, x ^ (k + 13) / (Nat.factorial (k + 13) : ℝ) ≤
        (x ^ 13 / (Nat.factorial 13 : ℝ)) * (3 / 13 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        have hidx : m + 1 + 13 = (m + 13) + 1 := by ring
        have hfac : (Nat.factorial ((m + 13) + 1) : ℝ) =
            ((m + 14 : ℝ)) * (Nat.factorial (m + 13) : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [hidx, pow_succ x (m + 13), hfac, pow_succ (3 / 13 : ℝ) m]
        have hstep : x / (m + 14 : ℝ) ≤ 3 / 13 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        have hrew : x ^ (m + 13) * x / ((m + 14 : ℝ) * (Nat.factorial (m + 13) : ℝ)) =
            (x ^ (m + 13) / (Nat.factorial (m + 13) : ℝ)) * (x / (m + 14 : ℝ)) := by
          field_simp [show (m + 14 : ℝ) ≠ 0 by positivity,
            show (Nat.factorial (m + 13) : ℝ) ≠ 0 by positivity]
        rw [hrew]
        have hle1 := mul_le_mul ih hstep (by positivity) (by positivity)
        linarith
    have hsum_tail : Summable (fun k : ℕ => x ^ (k + 13) / (Nat.factorial (k + 13) : ℝ)) :=
      hsum.summable.comp_injective (add_left_injective 13)
    have hsum_g : Summable (fun k : ℕ => (x ^ 13 / (Nat.factorial 13 : ℝ)) * (3 / 13 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    calc ∑' k : ℕ, x ^ (k + 13) / (Nat.factorial (k + 13) : ℝ)
        ≤ ∑' k : ℕ, (x ^ 13 / (Nat.factorial 13 : ℝ)) * (3 / 13 : ℝ) ^ k :=
          hsum_tail.tsum_le_tsum hgeom hsum_g
      _ = (x ^ 13 / (Nat.factorial 13 : ℝ)) * ∑' k : ℕ, (3 / 13 : ℝ) ^ k := tsum_mul_left
      _ = (x ^ 13 / (Nat.factorial 13 : ℝ)) * (1 - 3 / 13 : ℝ)⁻¹ := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = x ^ 13 / (Nat.factorial 13 : ℝ) * (13 / 10 : ℝ) := by norm_num
  linarith

/-- Certified upper bounds on `Real.tanh 1.3900794` and `Real.tanh 1.3900795` (needed for
`K_min > 0.89105` in Theorem 3). -/
lemma tanh_crossing_bounds :
    Real.tanh (1.3900794 : ℝ) < 0.8831885 ∧ Real.tanh (1.3900795 : ℝ) < 0.8831885 := by
  have htanh_eq : ∀ x : ℝ, Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := fun x => by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have h1 : Real.exp x * Real.exp x = Real.exp (2 * x) := by rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hpos : 0 < Real.exp x := Real.exp_pos x
    have hden : Real.exp (2 * x) + 1 ≠ 0 := by positivity
    have hch : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
    rw [show (Real.exp x - Real.exp (-x)) / 2 / ((Real.exp x + Real.exp (-x)) / 2) =
        ((Real.exp x - Real.exp (-x)) * Real.exp x) / ((Real.exp x + Real.exp (-x)) * Real.exp x) by
      field_simp]
    rw [sub_mul, add_mul, h1, h2]
    field_simp; ring
  constructor
  · rw [htanh_eq]
    have hup := (exp_bounds_on_0_3 (x := 2 * 1.3900794) (by norm_num) (by norm_num)).2
    have hnum : (∑ k ∈ Finset.range 13, (2 * 1.3900794 : ℝ) ^ k / (Nat.factorial k : ℝ)) +
        (2 * 1.3900794 : ℝ) ^ 13 / (Nat.factorial 13 : ℝ) * (13 / 10 : ℝ) < 16.1216 := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    have hexp_lt : Real.exp (2 * 1.3900794) < 16.1216 := lt_of_le_of_lt hup hnum
    have hdiv : 2 / (16.1216 + 1 : ℝ) < 2 / (Real.exp (2 * 1.3900794) + 1) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    linarith [show (1 - 2 / (16.1216 + 1 : ℝ)) < 0.8831885 by norm_num]
  · rw [htanh_eq]
    have hup := (exp_bounds_on_0_3 (x := 2 * 1.3900795) (by norm_num) (by norm_num)).2
    have hnum : (∑ k ∈ Finset.range 13, (2 * 1.3900795 : ℝ) ^ k / (Nat.factorial k : ℝ)) +
        (2 * 1.3900795 : ℝ) ^ 13 / (Nat.factorial 13 : ℝ) * (13 / 10 : ℝ) < 16.121592 := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    have hexp_lt : Real.exp (2 * 1.3900795) < 16.121592 := lt_of_le_of_lt hup hnum
    have hdiv : 2 / (16.121592 + 1 : ℝ) < 2 / (Real.exp (2 * 1.3900795) + 1) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    linarith [show (1 - 2 / (16.121592 + 1 : ℝ)) < 0.8831885 by norm_num]

/-- **Pointwise lower bound `K > 0.89105`** for all `Ha ≥ 0`, `Re > 0`, and `Λ₁ > 1.445795` (Step 3.4). -/
theorem hartmannK_ge_Kmin {Λ₁ Re Ha : ℝ} (hHa : 0 ≤ Ha)
    (hΛ₁_lo : (1.445795 : ℝ) < Λ₁) :
    (0.89105 : ℝ) < hartmannK Λ₁ Re Ha := by
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have htb := tanh_crossing_bounds
  have h3ReE : (0.89105 : ℝ) < (6 * Real.sqrt 2 / Real.pi ^ 2) * Re_E Λ₁ Ha := by
    by_cases hcase : Ha ≤ 1.3900795
    · -- Branch 1: `g₁(Ha) ≥ g₁(1.3900795)` since `hartmannM` is strictly increasing
      have hM_le : hartmannM Ha ≤ hartmannM 1.3900795 :=
        hartmannM_strictMonoOn.monotoneOn hHa (by norm_num) hcase
      have hM_pos : 0 < hartmannM Ha := lt_of_lt_of_le (by norm_num) (hartmannM_ge_three hHa)
      have hM_top : hartmannM 1.3900795 < 3.36681 := by
        simp only [hartmannM, show (1.3900795 : ℝ) ≠ 0 by norm_num, ↓reduceIte]
        have hden : 0 < (1.3900795 : ℝ) - Real.tanh 1.3900795 :=
          sub_pos.mpr (tanh_lt_self (by norm_num))
        rw [div_lt_iff₀ hden]
        have hsq : (1.3900795 : ℝ) ^ 2 = 1.93232101632025 := by norm_num
        rw [hsq]
        linarith [htb.2]
      have hM_lt : hartmannM Ha < 3.36681 := lt_of_le_of_lt hM_le hM_top
      have hge1 : Real.pi ^ 2 / (2 * Real.sqrt 2 * hartmannM Ha) ≤ Re_E Λ₁ Ha := le_max_left _ _
      have hmul : (6 * Real.sqrt 2 / Real.pi ^ 2) * (Real.pi ^ 2 / (2 * Real.sqrt 2 * hartmannM Ha)) =
          3 / hartmannM Ha := by
        have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hMne : hartmannM Ha ≠ 0 := hM_pos.ne'
        field_simp; ring
      have h3M : (0.89105 : ℝ) < 3 / hartmannM Ha := by
        rw [lt_div_iff₀ hM_pos]; linarith
      have hle := mul_le_mul_of_nonneg_left hge1 (by positivity : 0 ≤ 6 * Real.sqrt 2 / Real.pi ^ 2)
      linarith
    · -- Branch 2: `Ha > 1.3900795 > 1.3900794`, so `g₂(Ha) ≥ g₂(1.3900794)`
      push Not at hcase
      have hgt : (1.3900794 : ℝ) < Ha := by linarith
      have hsub : (1.3900794 : ℝ) - Real.tanh 1.3900794 < Ha - Real.tanh Ha :=
        sub_tanh_strictMonoOn (by norm_num) hHa hgt
      have hsub_lo : (0.5068909 : ℝ) < Ha - Real.tanh Ha := by linarith [htb.1]
      have hge2 : Real.sqrt 2 * Λ₁ * (Ha - Real.tanh Ha) ≤ Re_E Λ₁ Ha := le_max_right _ _
      have hmul : (6 * Real.sqrt 2 / Real.pi ^ 2) * (Real.sqrt 2 * Λ₁ * (Ha - Real.tanh Ha)) =
          12 * Λ₁ * (Ha - Real.tanh Ha) / Real.pi ^ 2 := by
        have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
        field_simp; nlinarith [h2]
      have hnum : (0.89105 : ℝ) * Real.pi ^ 2 < 12 * Λ₁ * (Ha - Real.tanh Ha) := by
        have hpi2 : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
        have hprod : (1.445795 : ℝ) * 0.5068909 < Λ₁ * (Ha - Real.tanh Ha) :=
          mul_lt_mul'' hΛ₁_lo hsub_lo (by norm_num) (by norm_num)
        linarith [show (0.89105 : ℝ) * (3.141593 : ℝ) ^ 2 < 12 * ((1.445795 : ℝ) * 0.5068909) by norm_num]
      have hdiv : (0.89105 : ℝ) < 12 * Λ₁ * (Ha - Real.tanh Ha) / Real.pi ^ 2 := by
        rw [lt_div_iff₀ (by positivity)]; exact hnum
      have hle := mul_le_mul_of_nonneg_left hge2 (by positivity : 0 ≤ 6 * Real.sqrt 2 / Real.pi ^ 2)
      linarith
  -- Conclude via `3 * Re_E ≤ max Re (3 * Re_E)`
  unfold hartmannK
  have hmax : 3 * Re_E Λ₁ Ha ≤ max Re (3 * Re_E Λ₁ Ha) := le_max_right _ _
  have h1 := mul_le_mul_of_nonneg_left hmax (by positivity : 0 ≤ 2 * Real.sqrt 2 / Real.pi ^ 2)
  have hL : (2 * Real.sqrt 2 / Real.pi ^ 2) * (3 * Re_E Λ₁ Ha) =
      (6 * Real.sqrt 2 / Real.pi ^ 2) * Re_E Λ₁ Ha := by ring
  linarith

/-! ## 3. Exact Algebraic Identities & Joule Dominance (`f_joule_bl(d) < f_lam`) -/

/-- Exact algebraic identities for `f_visc_bl` and `f_joule_bl` at `d = (K + 1/2)⁻¹` (Step 3.4). -/
lemma bl_friction_identities {Re Ha K : ℝ} (hK : 0 < K) :
    let d := (K + 1 / 2)⁻¹
    f_visc_bl Re d = (2 / Re) * K * (1 + 1 / (2 * K)) ^ 3 ∧
    f_joule_bl Re Ha d = (2 * Ha ^ 2 / (3 * Re * K)) * (1 - 1 / (4 * K)) := by
  intro d
  have hK12 : K + 1 / 2 ≠ 0 := by linarith
  have hKne : K ≠ 0 := hK.ne'
  have hd_pos : 0 < d := inv_pos.mpr (by linarith)
  have h1md : 1 - d / 2 = K / (K + 1 / 2) := by dsimp [d]; field_simp; ring
  constructor
  · simp only [f_visc_bl, h1md]
    dsimp [d]
    field_simp
  · simp only [f_joule_bl, h1md]
    dsimp [d]
    field_simp; ring

/-- **Joule dominance (`f_joule_bl(d) < f_lam`) for ALL `Ha ≥ 0` (Step 3.4):**
for `Ha ≥ 2` using `K ≥ (12 Λ₁ / π²)(Ha - tanh Ha)` and `tanh 2 > 0.964`, and for
`Ha ∈ [0, 2)` using `Ha² < 4`, `M(Ha) ≥ 3`, and `K > 0.89105`. -/
theorem joule_dominance_le_flam {Re Ha Λ₁ : ℝ} (hRe : 0 < Re) (hHa : 0 ≤ Ha)
    (hΛ₁_lo : (1.445795 : ℝ) < Λ₁) :
    let K := hartmannK Λ₁ Re Ha
    let d := (K + 1 / 2)⁻¹
    f_joule_bl Re Ha d ≤ f_lam Re Ha := by
  intro K d
  have hK_gt : (0.89105 : ℝ) < K := hartmannK_ge_Kmin hHa hΛ₁_lo
  have hK_pos : 0 < K := by linarith
  have hJ_eq := (bl_friction_identities (Re := Re) (Ha := Ha) hK_pos).2
  have hJ_le : f_joule_bl Re Ha d ≤ 2 * Ha ^ 2 / (3 * Re * K) := by
    rw [hJ_eq]
    have h1 : 1 - 1 / (4 * K) ≤ 1 := by linarith [show 0 < 1 / (4 * K) by positivity]
    have hnn : 0 ≤ 2 * Ha ^ 2 / (3 * Re * K) := by positivity
    nlinarith
  refine le_trans hJ_le ?_
  by_cases hHa2 : Ha < 2
  · -- `Ha ∈ [0, 2)`: `2 Ha² / (3 Re K) < 8 / (3 Re * 0.89105) < 6 / Re ≤ 2 M(Ha) / Re`
    have hM3 : 3 ≤ hartmannM Ha := hartmannM_ge_three hHa
    simp only [f_lam]
    have h1 : 2 * Ha ^ 2 / (3 * Re * K) ≤ 6 / Re := by
      rw [div_le_div_iff₀ (by positivity) hRe]
      have hHa_sq : Ha ^ 2 < 4 := by nlinarith
      nlinarith
    have h2 : 6 / Re ≤ 2 * hartmannM Ha / Re :=
      div_le_div_of_nonneg_right (by linarith) hRe.le
    linarith
  · -- `Ha ≥ 2`: `K ≥ (12 Λ₁ / π²)(Ha - tanh Ha)`, and `tanh Ha ≥ tanh 2 > 0.9`
    push Not at hHa2
    have hHa_pos : 0 < Ha := by linarith
    have hK_ge : (12 * Λ₁ / Real.pi ^ 2) * (Ha - Real.tanh Ha) ≤ K := by
      dsimp [K, hartmannK]
      have h1 : 3 * (Real.sqrt 2 * Λ₁ * (Ha - Real.tanh Ha)) ≤ max Re (3 * Re_E Λ₁ Ha) :=
        le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) (le_max_right _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Real.sqrt 2 / Real.pi ^ 2)
      have hL : (2 * Real.sqrt 2 / Real.pi ^ 2) * (3 * (Real.sqrt 2 * Λ₁ * (Ha - Real.tanh Ha))) =
          (12 * Λ₁ / Real.pi ^ 2) * (Ha - Real.tanh Ha) := by
        have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
        field_simp; rw [hs2]; ring
      linarith
    have htanh_ge : (0.9 : ℝ) ≤ Real.tanh Ha := by
      -- `tanh Ha = 1 - 2 / (e^{2 Ha} + 1) ≥ 1 - 2 / (e^4 + 1) ≥ 1 - 2 / 21 > 0.9`
      have hexp4 : (20 : ℝ) ≤ Real.exp (2 * Ha) := by
        have h4 : (4 : ℝ) ≤ 2 * Ha := by linarith
        have h1 : Real.exp 4 ≤ Real.exp (2 * Ha) := Real.exp_le_exp.mpr h4
        have h2 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num) 5
        have h3 : (20 : ℝ) ≤ ∑ k ∈ Finset.range 5, (4 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
          simp [Finset.sum_range_succ, Nat.factorial]; norm_num
        linarith
      have htanh_eq : Real.tanh Ha = 1 - 2 / (Real.exp (2 * Ha) + 1) := by
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
        have h1 : Real.exp Ha * Real.exp Ha = Real.exp (2 * Ha) := by rw [← Real.exp_add]; congr 1; ring
        have h2 : Real.exp (-Ha) * Real.exp Ha = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have hpos : 0 < Real.exp Ha := Real.exp_pos _
        have hden' : Real.exp (2 * Ha) + 1 ≠ 0 := by positivity
        have hch' : Real.exp Ha + Real.exp (-Ha) ≠ 0 := by positivity
        rw [show (Real.exp Ha - Real.exp (-Ha)) / 2 / ((Real.exp Ha + Real.exp (-Ha)) / 2) =
            ((Real.exp Ha - Real.exp (-Ha)) * Real.exp Ha) / ((Real.exp Ha + Real.exp (-Ha)) * Real.exp Ha) by
          field_simp]
        rw [sub_mul, add_mul, h1, h2]; field_simp; ring
      rw [htanh_eq]
      have hdiv : 2 / (Real.exp (2 * Ha) + 1) ≤ 2 / 21 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      linarith
    simp only [f_lam, hartmannM, hHa_pos.ne', ↓reduceIte]
    have hsub_pos : 0 < Ha - Real.tanh Ha := sub_pos.mpr (tanh_lt_self hHa_pos)
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hcoeff : Real.pi ^ 2 ≤ 36 * Λ₁ * Real.tanh Ha := by
      have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos]
      nlinarith
    have hprod : 3 * K * Real.tanh Ha ≥ Ha - Real.tanh Ha := by
      have h1 : (36 * Λ₁ * Real.tanh Ha / Real.pi ^ 2) * (Ha - Real.tanh Ha) ≤ 3 * K * Real.tanh Ha := by
        have hmul := mul_le_mul_of_nonneg_right hK_ge (by positivity : 0 ≤ 3 * Real.tanh Ha)
        have hrew : (12 * Λ₁ / Real.pi ^ 2) * (Ha - Real.tanh Ha) * (3 * Real.tanh Ha) =
            (36 * Λ₁ * Real.tanh Ha / Real.pi ^ 2) * (Ha - Real.tanh Ha) := by ring
        linarith
      have h2 : 1 ≤ 36 * Λ₁ * Real.tanh Ha / Real.pi ^ 2 := by
        rw [one_le_div (by positivity)]; exact hcoeff
      nlinarith
    rw [div_le_div_iff₀ (by positivity) hRe]
    have hdiv_le : 2 * Ha ^ 2 * Re ≤ 2 * (Ha ^ 2 * Real.tanh Ha / (Ha - Real.tanh Ha)) * (3 * Re * K) := by
      have hR : 2 * (Ha ^ 2 * Real.tanh Ha / (Ha - Real.tanh Ha)) * (3 * Re * K) =
          (2 * Ha ^ 2 * Re) * (3 * K * Real.tanh Ha / (Ha - Real.tanh Ha)) := by
        field_simp [hsub_pos.ne']
      rw [hR]
      have hge1 : 1 ≤ 3 * K * Real.tanh Ha / (Ha - Real.tanh Ha) :=
        (one_le_div hsub_pos).mpr hprod
      nlinarith [show 0 ≤ 2 * Ha ^ 2 * Re by positivity]
    exact hdiv_le

/-! ## 4. Main Theorem 3 (`thm:friction`) — Conditional Two-Sided Enclosure, Item (i), and Global Quadratic Part of (ii) -/

/-- **Theorem 3 (`thm:friction`, `eq:t3_enclosure`) — Conditional two-sided friction enclosure,
item (i), and global quadratic part of item (ii):**
for any `F : HartmannChannelFlow V`:
1. `f_lam Re Ha ≤ f_turb ≤ f_lam Re Ha + (4√2 / π²) ψ(ϱ) (1 + 1/(2K))³`;
2. Item (i): `Re ≤ Re_E(Ha) → f_turb = f_lam Re Ha`;
3. Global quadratic part of item (ii): `f_turb - f_lam Re Ha ≤ 14.73 * (max 0 (1 - ϱ))²`.
See Section 5 below for `hartmann_unique_crossing_and_Kmin`, `theorem3_item_ii_large_Ha`,
and `theorem3_item_iii_high_Re_plateau`. -/
theorem theorem3_hartmann_friction_enclosure {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : HartmannChannelFlow V) :
    let ϱ := Re_E F.Λ₁ F.Ha / F.Re
    let K := hartmannK F.Λ₁ F.Re F.Ha
    f_lam F.Re F.Ha ≤ F.f_turb ∧
    F.f_turb ≤ f_lam F.Re F.Ha + (4 * Real.sqrt 2 / Real.pi ^ 2) * frictionPsi ϱ * (1 + 1 / (2 * K)) ^ 3 ∧
    (F.Re ≤ Re_E F.Λ₁ F.Ha → F.f_turb = f_lam F.Re F.Ha) ∧
    F.f_turb - f_lam F.Re F.Ha ≤ (14.73 : ℝ) * (max 0 (1 - ϱ)) ^ 2 := by
  intro ϱ K
  have hUm := F.hUm; have hH := F.hH; have hRe := F.hRe; have hHa := F.hHa
  have hPfac_pos : 0 < F.U_m ^ 3 / (2 * F.H) := by positivity
  -- Helper: right-linearity of `Qb` from symmetry and left-linearity
  have hQb_add_right : ∀ x y z, F.Qb x (y + z) = F.Qb x y + F.Qb x z := fun x y z => by
    rw [F.hQb_symm, F.hQb_add_left, F.hQb_symm y x, F.hQb_symm z x]
  have hQb_smul_right : ∀ (c : ℝ) x y, F.Qb x (c • y) = c * F.Qb x y := fun c x y => by
    rw [F.hQb_symm, F.hQb_smul_left, F.hQb_symm y x]
  have hQb_sub_left : ∀ x y z, F.Qb (x - y) z = F.Qb x z - F.Qb y z := fun x y z => by
    rw [sub_eq_add_neg, F.hQb_add_left, ← neg_one_smul ℝ y, F.hQb_smul_left]; ring
  have hQb_sub_right : ∀ x y z, F.Qb x (y - z) = F.Qb x y - F.Qb x z := fun x y z => by
    rw [F.hQb_symm, hQb_sub_left, F.hQb_symm y x, F.hQb_symm z x]
  -- Step 3.1(a): Lower bound `f_lam ≤ f_turb` from laminar orthogonality `Qb U_H (u - U_H) = 0`
  have hflam_le : f_lam F.Re F.Ha ≤ F.f_turb := by
    have hsplit : F.Qb F.u F.u = F.Qb F.U_H F.U_H + F.Qb (F.u - F.U_H) (F.u - F.U_H) := by
      have hu_eq : F.u = F.U_H + (F.u - F.U_H) := by abel
      conv_lhs => rw [hu_eq]
      rw [F.hQb_add_left, hQb_add_right, hQb_add_right, F.hLamOrth_u,
        F.hQb_symm (F.u - F.U_H) F.U_H, F.hLamOrth_u]
      ring
    have hP_ge : F.Qb F.U_H F.U_H ≤ F.P := by
      linarith [F.hEnergy, F.hQb_nonneg (F.u - F.U_H)]
    rw [F.hLamDiss, F.hP_def] at hP_ge
    exact le_of_mul_le_mul_left hP_ge hPfac_pos
  -- Step 3.1(b) + Step 3.2: Background-field energy-inequality identity (`eq:bg_identity`)
  -- and Pythagorean dissipation identity for any `λ ∈ [0, 1]`, `d ∈ (0, 1)`
  have hBgMaster : ∀ (lam d : ℝ), lam ∈ Icc (0 : ℝ) 1 → d ∈ Ioo (0 : ℝ) 1 →
      lam * (F.Re / Re_E F.Λ₁ F.Ha) + (1 - lam) * ((2 * Real.sqrt 2 * F.Re / Real.pi ^ 2) * (d / (1 - d / 2))) ≤ 1 →
      F.f_turb ≤ f_lam F.Re F.Ha + (1 - lam) ^ 2 * (f_visc_bl F.Re d + f_joule_bl F.Re F.Ha d - f_lam F.Re F.Ha) := by
    intro lam d hlam hd hSpec
    let Φ : V := lam • F.U_H + (1 - lam) • F.U_bl d
    let v : V := F.u - Φ
    obtain ⟨R_H, R_bl, hMom, hRH, hRbl⟩ := F.hWeakMomentum lam d hlam hd
    -- `eq:bg_identity`: `P ≤ 2 P - Qb u u = Qb Φ Φ - (Qb v v + 2 (lam R_H + (1-lam) R_bl))`
    have hQu : F.Qb F.u F.u = F.Qb Φ Φ + 2 * F.Qb Φ v + F.Qb v v := by
      have hu_eq : F.u = Φ + v := by dsimp [v]; abel
      calc F.Qb F.u F.u = F.Qb (Φ + v) (Φ + v) := by rw [hu_eq]
        _ = F.Qb Φ (Φ + v) + F.Qb v (Φ + v) := F.hQb_add_left Φ v (Φ + v)
        _ = (F.Qb Φ Φ + F.Qb Φ v) + (F.Qb v Φ + F.Qb v v) := by
            rw [hQb_add_right Φ Φ v, hQb_add_right v Φ v]
        _ = F.Qb Φ Φ + 2 * F.Qb Φ v + F.Qb v v := by rw [F.hQb_symm v Φ]; ring
    have hQΦu : F.Qb Φ F.u = F.Qb Φ Φ + F.Qb Φ v := by
      have hu_eq : F.u = Φ + v := by dsimp [v]; abel
      conv_lhs => rw [hu_eq]
      rw [hQb_add_right]
    have hBgId : F.P ≤ F.Qb Φ Φ - (F.Qb v v + 2 * (lam * R_H + (1 - lam) * R_bl)) := by
      linarith [F.hEnergy, hMom, hQu, hQΦu]
    -- Spectral nonnegativity: `2 |lam R_H + (1-lam) R_bl| ≤ Qb v v`
    have hSpecPos : 0 ≤ F.Qb v v + 2 * (lam * R_H + (1 - lam) * R_bl) := by
      have h1 : -(2 * (lam * R_H + (1 - lam) * R_bl)) ≤
          lam * (2 * |R_H|) + (1 - lam) * (2 * |R_bl|) := by
        have ha : -R_H ≤ |R_H| := neg_le_abs R_H
        have hb : -R_bl ≤ |R_bl| := neg_le_abs R_bl
        have h1m : 0 ≤ 1 - lam := by linarith [hlam.2]
        nlinarith [hlam.1]
      have h2 : lam * (2 * |R_H|) + (1 - lam) * (2 * |R_bl|) ≤
          (lam * (F.Re / Re_E F.Λ₁ F.Ha) +
            (1 - lam) * ((2 * Real.sqrt 2 * F.Re / Real.pi ^ 2) * (d / (1 - d / 2)))) * F.Qb v v := by
        have h1m : 0 ≤ 1 - lam := by linarith [hlam.2]
        have ha := mul_le_mul_of_nonneg_left hRH hlam.1
        have hb := mul_le_mul_of_nonneg_left hRbl h1m
        linarith
      have h3 : (lam * (F.Re / Re_E F.Λ₁ F.Ha) +
            (1 - lam) * ((2 * Real.sqrt 2 * F.Re / Real.pi ^ 2) * (d / (1 - d / 2)))) * F.Qb v v ≤
          F.Qb v v := by
        have := mul_le_mul_of_nonneg_right hSpec (F.hQb_nonneg v)
        linarith
      linarith
    have hP_le : F.P ≤ F.Qb Φ Φ := by linarith
    -- Step 3.2: Exact Pythagorean identity `Qb Φ Φ = Qb U_H U_H + (1-λ)² (Qb U_bl U_bl - Qb U_H U_H)`
    have hOrth : F.Qb F.U_H (F.U_bl d) = F.Qb F.U_H F.U_H := by
      have h := F.hLamOrth_bl d hd
      rw [hQb_sub_right] at h
      linarith
    have hPyth : F.Qb Φ Φ = F.Qb F.U_H F.U_H + (1 - lam) ^ 2 * (F.Qb (F.U_bl d) (F.U_bl d) - F.Qb F.U_H F.U_H) := by
      dsimp [Φ]
      rw [F.hQb_add_left, hQb_add_right, hQb_add_right,
        F.hQb_smul_left, F.hQb_smul_left, F.hQb_smul_left, F.hQb_smul_left,
        hQb_smul_right, hQb_smul_right, hQb_smul_right, hQb_smul_right,
        F.hQb_symm (F.U_bl d) F.U_H, hOrth]
      ring
    rw [hPyth, F.hLamDiss, F.hBlDiss d hd, F.hP_def] at hP_le
    have hR : F.U_m ^ 3 / (2 * F.H) * f_lam F.Re F.Ha +
        (1 - lam) ^ 2 * (F.U_m ^ 3 / (2 * F.H) * (f_visc_bl F.Re d + f_joule_bl F.Re F.Ha d) -
          F.U_m ^ 3 / (2 * F.H) * f_lam F.Re F.Ha) =
        F.U_m ^ 3 / (2 * F.H) *
          (f_lam F.Re F.Ha + (1 - lam) ^ 2 * (f_visc_bl F.Re d + f_joule_bl F.Re F.Ha d - f_lam F.Re F.Ha)) := by
      ring
    rw [hR] at hP_le
    exact le_of_mul_le_mul_left hP_le hPfac_pos
  -- Step 3.4: Optimal spectral split and enclosure
  have hReE_pos : 0 < Re_E F.Λ₁ F.Ha := by
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    have hM_pos : 0 < hartmannM F.Ha := lt_of_lt_of_le (by norm_num) (hartmannM_ge_three hHa)
    positivity
  have hK_gt : (0.89105 : ℝ) < K := hartmannK_ge_Kmin hHa F.hΛ₁_lo
  have hK_pos : 0 < K := by linarith
  have hϱ_pos : 0 < ϱ := div_pos hReE_pos hRe
  -- Prove upper bound (`eq:t3_enclosure`)
  have hf_up : F.f_turb ≤ f_lam F.Re F.Ha +
      (4 * Real.sqrt 2 / Real.pi ^ 2) * frictionPsi ϱ * (1 + 1 / (2 * K)) ^ 3 := by
    by_cases hSub : F.Re ≤ Re_E F.Λ₁ F.Ha
    · -- Subcritical `ϱ ≥ 1`: take `λ = 1` and any `d = 1/2`
      have h1 : (1 : ℝ) * (F.Re / Re_E F.Λ₁ F.Ha) +
          (1 - 1) * ((2 * Real.sqrt 2 * F.Re / Real.pi ^ 2) * ((1 / 2) / (1 - (1 / 2) / 2))) ≤ 1 := by
        simp only [one_mul, sub_self, zero_mul, add_zero]
        exact (div_le_one hReE_pos).mpr hSub
      have hle := hBgMaster 1 (1 / 2) ⟨zero_le_one, le_rfl⟩ ⟨by norm_num, by norm_num⟩ h1
      simp only [sub_self, zero_pow two_ne_zero, zero_mul, add_zero] at hle
      have hϱ_ge : 1 ≤ ϱ := (one_le_div hRe).mpr hSub
      have hpsi0 : frictionPsi ϱ = 0 := by
        unfold frictionPsi
        simp only [show ¬ ϱ ≤ 1 / 3 by linarith, show ¬ ϱ < 1 by linarith, ↓reduceIte]
      rw [hpsi0, mul_zero, zero_mul, add_zero]
      exact hle
    · -- Supercritical `Re > Re_E(Ha)`, i.e. `0 < ϱ < 1`
      push Not at hSub
      have hϱ_lt : ϱ < 1 := (div_lt_one hRe).mpr hSub
      let θ : ℝ := max 0 ((3 * ϱ - 1) / (2 * ϱ))
      let lam : ℝ := θ * ϱ
      let d : ℝ := (K + 1 / 2)⁻¹
      have hθ_ge : 0 ≤ θ := le_max_left _ _
      have hθ_lt : θ < 1 := by
        dsimp [θ]
        rw [max_lt_iff]
        refine ⟨zero_lt_one, ?_⟩
        rw [div_lt_one (by linarith : 0 < 2 * ϱ)]
        linarith
      have hlam_mem : lam ∈ Icc (0 : ℝ) 1 := by
        dsimp [lam]
        refine ⟨mul_nonneg hθ_ge hϱ_pos.le, ?_⟩
        nlinarith [hθ_lt, hϱ_lt]
      have hd_mem : d ∈ Ioo (0 : ℝ) 1 := by
        dsimp [d]
        refine ⟨inv_pos.mpr (by linarith), ?_⟩
        rw [inv_lt_one_iff₀]; right; linarith
      -- Key identity: `(1 - lam) * Re / (1 - θ) = max Re (3 Re_E)`, hence `d / (1 - d/2) = K⁻¹` saturates!
      have hK_eq : K = (2 * Real.sqrt 2 * (1 - lam) * F.Re) / (Real.pi ^ 2 * (1 - θ)) := by
        dsimp [K, hartmannK]
        by_cases hϱ3 : ϱ ≤ 1 / 3
        · have hθ0 : θ = 0 := by
            dsimp [θ]; exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
          have hlam0 : lam = 0 := by dsimp [lam]; rw [hθ0, zero_mul]
          have hmax : max F.Re (3 * Re_E F.Λ₁ F.Ha) = F.Re := by
            apply max_eq_left
            have := (div_le_iff₀ hRe).mp hϱ3
            linarith
          rw [hθ0, hlam0, hmax]; ring
        · push Not at hϱ3
          have hθ1 : θ = (3 * ϱ - 1) / (2 * ϱ) := by
            dsimp [θ]; exact max_eq_right (div_nonneg (by linarith) (by linarith))
          have hlam1 : lam = (3 * ϱ - 1) / 2 := by
            dsimp [lam]; rw [hθ1]; field_simp [hϱ_pos.ne']
          have hmax : max F.Re (3 * Re_E F.Λ₁ F.Ha) = 3 * Re_E F.Λ₁ F.Ha := by
            apply max_eq_right
            have := (lt_div_iff₀ hRe).mp hϱ3
            linarith
          rw [hθ1, hlam1, hmax]
          have h1mθ : 1 - (3 * ϱ - 1) / (2 * ϱ) = (1 - ϱ) / (2 * ϱ) := by
            field_simp [hϱ_pos.ne']; ring
          have h1mlam : 1 - (3 * ϱ - 1) / 2 = (3 / 2 : ℝ) * (1 - ϱ) := by ring
          rw [h1mθ, h1mlam]
          have h1mϱ : 1 - ϱ ≠ 0 := by linarith
          have hϱne : ϱ ≠ 0 := hϱ_pos.ne'
          have hRene : F.Re ≠ 0 := hRe.ne'
          have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
          dsimp [ϱ] at *
          field_simp
      have hSpec : lam * (F.Re / Re_E F.Λ₁ F.Ha) +
          (1 - lam) * ((2 * Real.sqrt 2 * F.Re / Real.pi ^ 2) * (d / (1 - d / 2))) ≤ 1 := by
        have h1 : lam * (F.Re / Re_E F.Λ₁ F.Ha) = θ := by
          dsimp [lam, ϱ]
          have hRene : F.Re ≠ 0 := hRe.ne'
          have hREne : Re_E F.Λ₁ F.Ha ≠ 0 := hReE_pos.ne'
          field_simp
        have hd_rat : d / (1 - d / 2) = K⁻¹ := by
          dsimp [d]
          have hK12 : K + 1 / 2 ≠ 0 := by linarith
          have hKne : K ≠ 0 := hK_pos.ne'
          field_simp; ring
        rw [h1, hd_rat, hK_eq]
        have h1mθ : 1 - θ ≠ 0 := by linarith
        have h1mlam : 1 - lam ≠ 0 := by
          have : lam < 1 := by dsimp [lam]; nlinarith [hθ_lt, hϱ_lt]
          linarith
        have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hRene : F.Re ≠ 0 := hRe.ne'
        have h2 : (1 - lam) * (2 * Real.sqrt 2 * F.Re / Real.pi ^ 2 *
            (2 * Real.sqrt 2 * (1 - lam) * F.Re / (Real.pi ^ 2 * (1 - θ)))⁻¹) = 1 - θ := by
          field_simp
        rw [h2]; linarith
      have hbg := hBgMaster lam d hlam_mem hd_mem hSpec
      have hjoule := joule_dominance_le_flam hRe hHa F.hΛ₁_lo
      have hvisc := (bl_friction_identities (Re := F.Re) (Ha := F.Ha) hK_pos).1
      -- Drop `f_joule_bl d - f_lam ≤ 0`
      have hstep : F.f_turb ≤ f_lam F.Re F.Ha + (1 - lam) ^ 2 * f_visc_bl F.Re d := by
        have hnn : 0 ≤ (1 - lam) ^ 2 := sq_nonneg _
        have : (1 - lam) ^ 2 * (f_visc_bl F.Re d + f_joule_bl F.Re F.Ha d - f_lam F.Re F.Ha) ≤
            (1 - lam) ^ 2 * f_visc_bl F.Re d :=
          mul_le_mul_of_nonneg_left (by linarith) hnn
        linarith
      -- Rewrite `(1 - lam)² * f_visc_bl = (4√2 / π²) * ((1 - lam)³ / (1 - θ)) * (1 + 1/(2K))³`
      have hpsi_eq : (1 - lam) ^ 3 / (1 - θ) = frictionPsi ϱ := by
        unfold frictionPsi
        by_cases hϱ3 : ϱ ≤ 1 / 3
        · simp only [hϱ3, ↓reduceIte]
          have hθ0 : θ = 0 := by
            dsimp [θ]; exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
          have hlam0 : lam = 0 := by dsimp [lam]; rw [hθ0, zero_mul]
          rw [hθ0, hlam0]; norm_num
        · simp only [hϱ3, hϱ_lt, ↓reduceIte]
          push Not at hϱ3
          have hθ1 : θ = (3 * ϱ - 1) / (2 * ϱ) := by
            dsimp [θ]; exact max_eq_right (div_nonneg (by linarith) (by linarith))
          have hlam1 : lam = (3 * ϱ - 1) / 2 := by
            dsimp [lam]; rw [hθ1]; field_simp [hϱ_pos.ne']
          rw [hθ1, hlam1]
          have h1mϱ : 1 - ϱ ≠ 0 := by linarith
          have hϱne : ϱ ≠ 0 := hϱ_pos.ne'
          have h1mθ : 1 - (3 * ϱ - 1) / (2 * ϱ) = (1 - ϱ) / (2 * ϱ) := by
            field_simp [hϱne]; ring
          have h1mlam : 1 - (3 * ϱ - 1) / 2 = (3 / 2 : ℝ) * (1 - ϱ) := by ring
          rw [h1mθ, h1mlam]
          field_simp [h1mϱ, hϱne]; ring
      have hEq : (1 - lam) ^ 2 * f_visc_bl F.Re d =
          (4 * Real.sqrt 2 / Real.pi ^ 2) * frictionPsi ϱ * (1 + 1 / (2 * K)) ^ 3 := by
        rw [hvisc, ← hpsi_eq]
        have hK_mul : (2 / F.Re) * K = (4 * Real.sqrt 2 / Real.pi ^ 2) * ((1 - lam) / (1 - θ)) := by
          rw [hK_eq]
          have hRene : F.Re ≠ 0 := hRe.ne'
          have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
          have h1mθ : 1 - θ ≠ 0 := by linarith
          field_simp; ring
        calc (1 - lam) ^ 2 * ((2 / F.Re) * K * (1 + 1 / (2 * K)) ^ 3)
            = (1 - lam) ^ 2 * ((4 * Real.sqrt 2 / Real.pi ^ 2) * ((1 - lam) / (1 - θ)) * (1 + 1 / (2 * K)) ^ 3) := by
              rw [hK_mul]
          _ = (4 * Real.sqrt 2 / Real.pi ^ 2) * ((1 - lam) ^ 3 / (1 - θ)) * (1 + 1 / (2 * K)) ^ 3 := by ring
      linarith
  -- Corollaries (i) and (ii)
  refine ⟨hflam_le, hf_up, ?_, ?_⟩
  · -- Corollary (i): `Re ≤ Re_E → f_turb = f_lam`
    intro hSub
    have hϱ_ge : 1 ≤ ϱ := (one_le_div hRe).mpr hSub
    have hpsi0 : frictionPsi ϱ = 0 := by
      unfold frictionPsi
      simp only [show ¬ ϱ ≤ 1 / 3 by linarith, show ¬ ϱ < 1 by linarith, ↓reduceIte]
    rw [hpsi0, mul_zero, zero_mul, add_zero] at hf_up
    linarith
  · -- Corollary (ii): `f_turb - f_lam ≤ 14.73 * (max 0 (1 - ϱ))²`
    have hpsi_le : frictionPsi ϱ ≤ (27 / 4 : ℝ) * (max 0 (1 - ϱ)) ^ 2 := by
      unfold frictionPsi
      by_cases h1 : ϱ ≤ 1 / 3
      · simp only [h1, ↓reduceIte]
        have hm : 2 / 3 ≤ max 0 (1 - ϱ) := le_trans (by linarith) (le_max_right _ _)
        nlinarith
      · simp only [h1, ↓reduceIte]
        by_cases h2 : ϱ < 1
        · simp only [h2, ↓reduceIte]
          rw [max_eq_right (show (0 : ℝ) ≤ 1 - ϱ by linarith)]
          nlinarith [sq_nonneg (1 - ϱ)]
        · simp only [h2, ↓reduceIte]
          rw [max_eq_left (show 1 - ϱ ≤ (0 : ℝ) by linarith)]
          norm_num
    have hK_cube : (1 + 1 / (2 * K)) ^ 3 < (1 + 1 / (2 * 0.89105 : ℝ)) ^ 3 := by
      have hinv : 1 / (2 * K) < 1 / (2 * 0.89105 : ℝ) :=
        div_lt_div_of_pos_left zero_lt_one (by norm_num) (by linarith)
      have hbase : 0 ≤ 1 + 1 / (2 * K) := by positivity
      exact pow_lt_pow_left₀ (by linarith) hbase (by norm_num)
    have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
    have hs2_hi : Real.sqrt 2 < 1.414214 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hcoef : (4 * Real.sqrt 2 / Real.pi ^ 2) * (27 / 4 : ℝ) * (1 + 1 / (2 * K)) ^ 3 ≤ 14.73 := by
      have hpi2 : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith [Real.pi_pos]
      have h1 : 4 * Real.sqrt 2 / Real.pi ^ 2 < 4 * 1.414214 / (3.141592 : ℝ) ^ 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [Real.sqrt_nonneg 2]
      have hprod : (4 * Real.sqrt 2 / Real.pi ^ 2) * (1 + 1 / (2 * K)) ^ 3 <
          (4 * 1.414214 / (3.141592 : ℝ) ^ 2) * (1 + 1 / (2 * 0.89105 : ℝ)) ^ 3 :=
        mul_lt_mul'' h1 hK_cube (by positivity) (by positivity)
      have hnum : (4 * 1.414214 / (3.141592 : ℝ) ^ 2) * (27 / 4 : ℝ) * (1 + 1 / (2 * 0.89105 : ℝ)) ^ 3 ≤ 14.73 := by
        norm_num
      nlinarith
    have hstep1 : (4 * Real.sqrt 2 / Real.pi ^ 2) * frictionPsi ϱ * (1 + 1 / (2 * K)) ^ 3 ≤
        ((4 * Real.sqrt 2 / Real.pi ^ 2) * (27 / 4 : ℝ) * (1 + 1 / (2 * K)) ^ 3) * (max 0 (1 - ϱ)) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hpsi_le (by positivity : 0 ≤ (4 * Real.sqrt 2 / Real.pi ^ 2) * (1 + 1 / (2 * K)) ^ 3)
      linarith
    have hstep2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (max 0 (1 - ϱ)))
    linarith

/-! ## 5. Unique Crossing `Ha_* ∈ (1.3900794, 1.3900795)`, `K_min ≥ 0.8910524`, Item (ii) `3.87`, and Item (iii) Plateau `0.5732` -/

/-- Certified degree-18 Taylor bounds on `Real.exp x` for `x ∈ [0, 3]` (error `< 2 × 10^{-8}`). -/
lemma exp_bounds_on_0_3_deg18 {x : ℝ} (hx0 : 0 ≤ x) (hx3 : x ≤ 3) :
    (∑ k ∈ Finset.range 18, x ^ k / (Nat.factorial k : ℝ)) ≤ Real.exp x ∧
    Real.exp x ≤ (∑ k ∈ Finset.range 18, x ^ k / (Nat.factorial k : ℝ)) +
      x ^ 18 / (Nat.factorial 18 : ℝ) * (6 / 5 : ℝ) := by
  have h1 : (∑ k ∈ Finset.range 18, x ^ k / (Nat.factorial k : ℝ)) ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg hx0 18
  refine ⟨h1, ?_⟩
  have htail : Real.exp x - ∑ k ∈ Finset.range 18, x ^ k / (Nat.factorial k : ℝ) ≤
      x ^ 18 / (Nat.factorial 18 : ℝ) * (6 / 5 : ℝ) := by
    have hsum : HasSum (fun k : ℕ => x ^ k / (Nat.factorial k : ℝ)) (Real.exp x) := by
      simp [Real.exp_eq_exp_ℝ, NormedSpace.expSeries_div_hasSum_exp]
    have hEq := hsum.summable.sum_add_tsum_nat_add 18
    rw [hsum.tsum_eq] at hEq
    have hrem : Real.exp x - ∑ k ∈ Finset.range 18, x ^ k / (Nat.factorial k : ℝ) =
        ∑' k : ℕ, x ^ (k + 18) / (Nat.factorial (k + 18) : ℝ) := by linarith
    rw [hrem]
    have hgeom : ∀ k : ℕ, x ^ (k + 18) / (Nat.factorial (k + 18) : ℝ) ≤
        (x ^ 18 / (Nat.factorial 18 : ℝ)) * (1 / 6 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        have hidx : m + 1 + 18 = (m + 18) + 1 := by ring
        have hfac : (Nat.factorial ((m + 18) + 1) : ℝ) =
            ((m + 19 : ℝ)) * (Nat.factorial (m + 18) : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [hidx, pow_succ x (m + 18), hfac, pow_succ (1 / 6 : ℝ) m]
        have hstep : x / (m + 19 : ℝ) ≤ 1 / 6 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        have hrew : x ^ (m + 18) * x / ((m + 19 : ℝ) * (Nat.factorial (m + 18) : ℝ)) =
            (x ^ (m + 18) / (Nat.factorial (m + 18) : ℝ)) * (x / (m + 19 : ℝ)) := by
          field_simp [show (m + 19 : ℝ) ≠ 0 by positivity,
            show (Nat.factorial (m + 18) : ℝ) ≠ 0 by positivity]
        rw [hrew]
        have hle1 := mul_le_mul ih hstep (by positivity) (by positivity)
        linarith
    have hsum_tail : Summable (fun k : ℕ => x ^ (k + 18) / (Nat.factorial (k + 18) : ℝ)) :=
      hsum.summable.comp_injective (add_left_injective 18)
    have hsum_g : Summable (fun k : ℕ => (x ^ 18 / (Nat.factorial 18 : ℝ)) * (1 / 6 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    calc ∑' k : ℕ, x ^ (k + 18) / (Nat.factorial (k + 18) : ℝ)
        ≤ ∑' k : ℕ, (x ^ 18 / (Nat.factorial 18 : ℝ)) * (1 / 6 : ℝ) ^ k :=
          hsum_tail.tsum_le_tsum hgeom hsum_g
      _ = (x ^ 18 / (Nat.factorial 18 : ℝ)) * ∑' k : ℕ, (1 / 6 : ℝ) ^ k := tsum_mul_left
      _ = (x ^ 18 / (Nat.factorial 18 : ℝ)) * (1 - 1 / 6 : ℝ)⁻¹ := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = x ^ 18 / (Nat.factorial 18 : ℝ) * (6 / 5 : ℝ) := by norm_num
  linarith

/-- Two-sided certified bounds on `Real.tanh 1.3900794` and `Real.tanh 1.3900795` to 9 digits. -/
lemma tanh_crossing_bounds_tight :
    (0.883188356 : ℝ) < Real.tanh 1.3900794 ∧ Real.tanh (1.3900794 : ℝ) < 0.883188357 ∧
    (0.883188377 : ℝ) < Real.tanh 1.3900795 ∧ Real.tanh (1.3900795 : ℝ) < 0.883188379 := by
  have htanh_eq : ∀ x : ℝ, Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := fun x => by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have h1 : Real.exp x * Real.exp x = Real.exp (2 * x) := by rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hpos : 0 < Real.exp x := Real.exp_pos x
    have hden : Real.exp (2 * x) + 1 ≠ 0 := by positivity
    have hch : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
    rw [show (Real.exp x - Real.exp (-x)) / 2 / ((Real.exp x + Real.exp (-x)) / 2) =
        ((Real.exp x - Real.exp (-x)) * Real.exp x) / ((Real.exp x + Real.exp (-x)) * Real.exp x) by
      field_simp]
    rw [sub_mul, add_mul, h1, h2]
    field_simp; ring
  have h0 := exp_bounds_on_0_3_deg18 (x := 2 * 1.3900794) (by norm_num) (by norm_num)
  have h1 := exp_bounds_on_0_3_deg18 (x := 2 * 1.3900795) (by norm_num) (by norm_num)
  have h0_lo : (16.1215808 : ℝ) < Real.exp (2 * 1.3900794) := by
    have hnum : (16.1215808 : ℝ) < ∑ k ∈ Finset.range 18, (2 * 1.3900794 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    linarith [h0.1]
  have h0_hi : Real.exp (2 * 1.3900794) < 16.1215809 := by
    have hnum : (∑ k ∈ Finset.range 18, (2 * 1.3900794 : ℝ) ^ k / (Nat.factorial k : ℝ)) +
        (2 * 1.3900794 : ℝ) ^ 18 / (Nat.factorial 18 : ℝ) * (6 / 5 : ℝ) < 16.1215809 := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    linarith [h0.2]
  have h1_lo : (16.1215840 : ℝ) < Real.exp (2 * 1.3900795) := by
    have hnum : (16.1215840 : ℝ) < ∑ k ∈ Finset.range 18, (2 * 1.3900795 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    linarith [h1.1]
  have h1_hi : Real.exp (2 * 1.3900795) < 16.1215841 := by
    have hnum : (∑ k ∈ Finset.range 18, (2 * 1.3900795 : ℝ) ^ k / (Nat.factorial k : ℝ)) +
        (2 * 1.3900795 : ℝ) ^ 18 / (Nat.factorial 18 : ℝ) * (6 / 5 : ℝ) < 16.1215841 := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    linarith [h1.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [htanh_eq]
    have hdiv : 2 / (Real.exp (2 * 1.3900794) + 1) < 2 / (16.1215808 + 1 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
    linarith [show (0.883188356 : ℝ) < 1 - 2 / (16.1215808 + 1 : ℝ) by norm_num]
  · rw [htanh_eq]
    have hdiv : 2 / (16.1215809 + 1 : ℝ) < 2 / (Real.exp (2 * 1.3900794) + 1) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    linarith [show 1 - 2 / (16.1215809 + 1 : ℝ) < (0.883188357 : ℝ) by norm_num]
  · rw [htanh_eq]
    have hdiv : 2 / (Real.exp (2 * 1.3900795) + 1) < 2 / (16.1215840 + 1 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
    linarith [show (0.883188377 : ℝ) < 1 - 2 / (16.1215840 + 1 : ℝ) by norm_num]
  · rw [htanh_eq]
    have hdiv : 2 / (16.1215841 + 1 : ℝ) < 2 / (Real.exp (2 * 1.3900795) + 1) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    linarith [show 1 - 2 / (16.1215841 + 1 : ℝ) < (0.883188379 : ℝ) by norm_num]

/-- **Unique crossing `Ha_* ∈ (1.3900794, 1.3900795)` and certified `K_min ≥ 0.8910524 > 0.891052`:**
for any `Λ₁ ∈ (1.44579648, 1.44579650)` (kept separate from the wider `HartmannChannelFlow`
fields and certified for `Λ₁ = j₀₁² / 4` by `besselJ0_first_zero_bounds`), the two branches of
`Re_E Λ₁ Ha` have a unique crossing `Ha_* ≥ 0` among all nonnegative `Ha`, which lies in
`(1.3900794, 1.3900795)`, strictly minimizes `Re_E Λ₁ Ha` over `Ha ≥ 0`, and satisfies
`0.8910524 ≤ (6 √2 / π²) Re_E Λ₁ Ha_* ≤ hartmannK Λ₁ Re Ha` for all `Re` and `Ha ≥ 0`. -/
theorem hartmann_unique_crossing_and_Kmin {Λ₁ : ℝ}
    (hΛ₁_lo : (1.44579648 : ℝ) < Λ₁) (hΛ₁_hi : Λ₁ < 1.44579650) :
    ∃ Ha_star : ℝ, 0 ≤ Ha_star ∧
      Real.pi ^ 2 / (2 * Real.sqrt 2 * hartmannM Ha_star) =
        Real.sqrt 2 * Λ₁ * (Ha_star - Real.tanh Ha_star) ∧
      (∀ Ha' ≥ 0,
        Real.pi ^ 2 / (2 * Real.sqrt 2 * hartmannM Ha') =
          Real.sqrt 2 * Λ₁ * (Ha' - Real.tanh Ha') → Ha' = Ha_star) ∧
      Ha_star ∈ Ioo (1.3900794 : ℝ) 1.3900795 ∧
      (∀ Ha ≥ 0, Re_E Λ₁ Ha_star ≤ Re_E Λ₁ Ha) ∧
      (∀ Ha ≥ 0, Ha ≠ Ha_star → Re_E Λ₁ Ha_star < Re_E Λ₁ Ha) ∧
      (0.8910524 : ℝ) ≤ (6 * Real.sqrt 2 / Real.pi ^ 2) * Re_E Λ₁ Ha_star ∧
      (∀ Re Ha : ℝ, 0 ≤ Ha →
        (6 * Real.sqrt 2 / Real.pi ^ 2) * Re_E Λ₁ Ha_star ≤ hartmannK Λ₁ Re Ha) := by
  let g1 : ℝ → ℝ := fun Ha => Real.pi ^ 2 / (2 * Real.sqrt 2 * hartmannM Ha)
  let g2 : ℝ → ℝ := fun Ha => Real.sqrt 2 * Λ₁ * (Ha - Real.tanh Ha)
  have hΛ₁_pos : 0 < Λ₁ := by linarith
  have hg1_anti : StrictAntiOn g1 (Ici 0) := by
    intro a ha b hb hab
    dsimp [g1]
    have hMa : 0 < hartmannM a := lt_of_lt_of_le (by norm_num) (hartmannM_ge_three ha)
    have hlt := hartmannM_strictMonoOn ha hb hab
    exact div_lt_div_of_pos_left (by positivity) (by positivity) (by nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)])
  have hg2_mono : StrictMonoOn g2 (Ici 0) := by
    intro a ha b hb hab
    dsimp [g2]
    exact mul_lt_mul_of_pos_left (sub_tanh_strictMonoOn ha hb hab) (by positivity)
  have hpi_lo : (3.1415926535 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (3.1415926536 : ℝ) := by linarith [Real.pi_lt_d20]
  obtain ⟨ht0_lo, ht0_hi, ht1_lo, ht1_hi⟩ := tanh_crossing_bounds_tight
  -- Multiply by `6 √2 / π²` to eliminate `√2` when comparing `g1` and `g2`:
  -- `(6 √2 / π²) g1(Ha) = 3 / hartmannM Ha` and `(6 √2 / π²) g2(Ha) = 12 Λ₁ (Ha - tanh Ha) / π²`.
  have hscale1 : ∀ Ha ≥ 0, (6 * Real.sqrt 2 / Real.pi ^ 2) * g1 Ha = 3 / hartmannM Ha := fun Ha hHa => by
    dsimp [g1]
    have hM_ne : hartmannM Ha ≠ 0 := (lt_of_lt_of_le (by norm_num) (hartmannM_ge_three hHa)).ne'
    have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp; ring
  have hscale2 : ∀ Ha : ℝ, (6 * Real.sqrt 2 / Real.pi ^ 2) * g2 Ha =
      12 * Λ₁ * (Ha - Real.tanh Ha) / Real.pi ^ 2 := fun Ha => by
    dsimp [g2]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    field_simp; rw [h2]; ring
  have hM0_hi : hartmannM 1.3900794 < 3.36680477 := by
    simp only [hartmannM, show (1.3900794 : ℝ) ≠ 0 by norm_num, ↓reduceIte]
    have hden : 0 < (1.3900794 : ℝ) - Real.tanh 1.3900794 := sub_pos.mpr (tanh_lt_self (by norm_num))
    rw [div_lt_iff₀ hden]; nlinarith [ht0_hi]
  have hM1_lo : (3.36680479 : ℝ) < hartmannM 1.3900795 := by
    simp only [hartmannM, show (1.3900795 : ℝ) ≠ 0 by norm_num, ↓reduceIte]
    have hden : 0 < (1.3900795 : ℝ) - Real.tanh 1.3900795 := sub_pos.mpr (tanh_lt_self (by norm_num))
    rw [lt_div_iff₀ hden]; nlinarith [ht1_lo]
  have hM1_hi : hartmannM 1.3900795 < 3.36680482 := by
    simp only [hartmannM, show (1.3900795 : ℝ) ≠ 0 by norm_num, ↓reduceIte]
    have hden : 0 < (1.3900795 : ℝ) - Real.tanh 1.3900795 := sub_pos.mpr (tanh_lt_self (by norm_num))
    rw [div_lt_iff₀ hden]; nlinarith [ht1_hi]
  have hK1_0_lo : (0.891052555 : ℝ) < 3 / hartmannM 1.3900794 := by
    rw [lt_div_iff₀ (lt_of_lt_of_le (by norm_num) (hartmannM_ge_three (by norm_num)))]; linarith
  have hK1_1_hi : 3 / hartmannM 1.3900795 < (0.891052552 : ℝ) := by
    rw [div_lt_iff₀ (lt_of_lt_of_le (by norm_num) (hartmannM_ge_three (by norm_num)))]; linarith
  have hK1_1_lo : (0.89105254 : ℝ) < 3 / hartmannM 1.3900795 := by
    rw [lt_div_iff₀ (lt_of_lt_of_le (by norm_num) (hartmannM_ge_three (by norm_num)))]; linarith
  have hK2_0_hi : 12 * Λ₁ * (1.3900794 - Real.tanh 1.3900794) / Real.pi ^ 2 < (0.89105250 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    have hpi2 : (3.1415926535 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith [Real.pi_pos]
    have hsub_hi : (1.3900794 : ℝ) - Real.tanh 1.3900794 < 0.506891044 := by linarith
    have hprod : Λ₁ * (1.3900794 - Real.tanh 1.3900794) < 1.44579650 * 0.506891044 :=
      mul_lt_mul'' hΛ₁_hi hsub_hi hΛ₁_pos.le (sub_pos.mpr (tanh_lt_self (by norm_num))).le
    nlinarith
  have hK2_0_lo : (0.89105247 : ℝ) < 12 * Λ₁ * (1.3900794 - Real.tanh 1.3900794) / Real.pi ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    have hpi2 : Real.pi ^ 2 < (3.1415926536 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
    have hsub_lo : (0.506891043 : ℝ) < 1.3900794 - Real.tanh 1.3900794 := by linarith
    have hprod : (1.44579648 : ℝ) * 0.506891043 < Λ₁ * (1.3900794 - Real.tanh 1.3900794) :=
      mul_lt_mul'' hΛ₁_lo hsub_lo (by norm_num) (by norm_num)
    nlinarith
  have hK2_1_lo : (0.89105260 : ℝ) < 12 * Λ₁ * (1.3900795 - Real.tanh 1.3900795) / Real.pi ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    have hpi2 : Real.pi ^ 2 < (3.1415926536 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
    have hsub_lo : (0.506891121 : ℝ) < 1.3900795 - Real.tanh 1.3900795 := by linarith
    have hprod : (1.44579648 : ℝ) * 0.506891121 < Λ₁ * (1.3900795 - Real.tanh 1.3900795) :=
      mul_lt_mul'' hΛ₁_lo hsub_lo (by norm_num) (by norm_num)
    nlinarith
  have hpos_scale : 0 < 6 * Real.sqrt 2 / Real.pi ^ 2 := by positivity
  have hdiff0 : 0 < g1 1.3900794 - g2 1.3900794 := by
    have : 0 < (6 * Real.sqrt 2 / Real.pi ^ 2) * (g1 1.3900794 - g2 1.3900794) := by
      rw [mul_sub, hscale1 _ (by norm_num), hscale2]; linarith
    exact pos_of_mul_pos_right this hpos_scale.le
  have hdiff1 : g1 1.3900795 - g2 1.3900795 < 0 := by
    have : (6 * Real.sqrt 2 / Real.pi ^ 2) * (g1 1.3900795 - g2 1.3900795) < 0 := by
      rw [mul_sub, hscale1 _ (by norm_num), hscale2]; linarith
    exact neg_of_mul_neg_right this hpos_scale.le
  -- Continuity of `g1 - g2` on `[1.3900794, 1.3900795]` (where `Ha > 0` and `Ha - tanh Ha > 0`).
  have htanh_cont : Continuous Real.tanh := by
    have hrew : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
    rw [hrew]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')
  have hcont : ContinuousOn (fun Ha => g1 Ha - g2 Ha) (Icc (1.3900794 : ℝ) 1.3900795) := by
    have hM_cont : ContinuousOn hartmannM (Icc (1.3900794 : ℝ) 1.3900795) := by
      refine ContinuousOn.congr (f := fun Ha => Ha ^ 2 * Real.tanh Ha / (Ha - Real.tanh Ha)) ?_ ?_
      · refine ContinuousOn.div ((continuous_pow 2).mul htanh_cont).continuousOn
          (continuous_id.sub htanh_cont).continuousOn (fun Ha hHa => ?_)
        exact (sub_pos.mpr (tanh_lt_self (lt_of_lt_of_le (by norm_num) hHa.1))).ne'
      · intro Ha hHa
        have hpos : Ha ≠ 0 := (lt_of_lt_of_le (by norm_num) hHa.1).ne'
        simp [hartmannM, hpos]
    have hg1_cont : ContinuousOn g1 (Icc (1.3900794 : ℝ) 1.3900795) :=
      ContinuousOn.div continuousOn_const (continuousOn_const.mul hM_cont) (fun Ha hHa => by
        have hM_pos : 0 < hartmannM Ha := lt_of_lt_of_le (by norm_num) (hartmannM_ge_three (by linarith [hHa.1]))
        positivity)
    have hg2_cont : ContinuousOn g2 (Icc (1.3900794 : ℝ) 1.3900795) :=
      (continuous_const.mul (continuous_id.sub htanh_cont)).continuousOn
    exact hg1_cont.sub hg2_cont
  obtain ⟨Ha_star, hHa_mem, hHa_zero⟩ := intermediate_value_Icc' (by norm_num : (1.3900794 : ℝ) ≤ 1.3900795)
    hcont ⟨hdiff1.le, hdiff0.le⟩
  have hHa_open : Ha_star ∈ Ioo (1.3900794 : ℝ) 1.3900795 := by
    refine ⟨lt_of_le_of_ne hHa_mem.1 ?_, lt_of_le_of_ne hHa_mem.2 ?_⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  have hHa_nn : 0 ≤ Ha_star := by linarith [hHa_open.1]
  have hEq : g1 Ha_star = g2 Ha_star := sub_eq_zero.mp hHa_zero
  have hMin : ∀ Ha ≥ 0, Re_E Λ₁ Ha_star ≤ Re_E Λ₁ Ha := by
    intro Ha hHa
    have hReE_star : Re_E Λ₁ Ha_star = g1 Ha_star := by
      unfold Re_E; change max (g1 Ha_star) (g2 Ha_star) = g1 Ha_star; rw [hEq, max_self]
    rw [hReE_star]
    by_cases hle : Ha ≤ Ha_star
    · exact le_trans (hg1_anti.antitoneOn hHa hHa_nn hle) (le_max_left _ _)
    · push Not at hle
      rw [hEq]
      exact le_trans (hg2_mono.monotoneOn hHa_nn hHa hle.le) (le_max_right _ _)
  have hKmin : (0.8910524 : ℝ) ≤ (6 * Real.sqrt 2 / Real.pi ^ 2) * Re_E Λ₁ Ha_star := by
    have hReE_star : Re_E Λ₁ Ha_star = g2 Ha_star := by
      unfold Re_E; change max (g1 Ha_star) (g2 Ha_star) = g2 Ha_star; rw [hEq, max_self]
    rw [hReE_star, hscale2]
    have hsub_lt := sub_tanh_strictMonoOn (by norm_num) hHa_nn hHa_open.1
    have hgt : 12 * Λ₁ * (1.3900794 - Real.tanh 1.3900794) / Real.pi ^ 2 <
        12 * Λ₁ * (Ha_star - Real.tanh Ha_star) / Real.pi ^ 2 :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsub_lt (by positivity)) (by positivity)
    linarith
  have hStrictMin : ∀ Ha ≥ 0, Ha ≠ Ha_star → Re_E Λ₁ Ha_star < Re_E Λ₁ Ha := by
    intro Ha hHa hne
    have hReE_star : Re_E Λ₁ Ha_star = g1 Ha_star := by
      unfold Re_E; change max (g1 Ha_star) (g2 Ha_star) = g1 Ha_star; rw [hEq, max_self]
    rw [hReE_star]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact lt_of_lt_of_le (hg1_anti hHa hHa_nn hlt) (le_max_left _ _)
    · rw [hEq]
      exact lt_of_lt_of_le (hg2_mono hHa_nn hHa hgt) (le_max_right _ _)
  have hUniq : ∀ Ha' ≥ 0, g1 Ha' = g2 Ha' → Ha' = Ha_star := by
    intro Ha' hHa'_nn hEq'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hg1_anti hHa'_nn hHa_nn hlt
      have h2 := hg2_mono hHa'_nn hHa_nn hlt
      linarith
    · have h1 := hg1_anti hHa_nn hHa'_nn hgt
      have h2 := hg2_mono hHa_nn hHa'_nn hgt
      linarith
  have hKbound : ∀ Re Ha : ℝ, 0 ≤ Ha →
      (6 * Real.sqrt 2 / Real.pi ^ 2) * Re_E Λ₁ Ha_star ≤ hartmannK Λ₁ Re Ha := by
    intro Re Ha hHa
    unfold hartmannK
    have h1 : 3 * Re_E Λ₁ Ha_star ≤ max Re (3 * Re_E Λ₁ Ha) :=
      le_trans (mul_le_mul_of_nonneg_left (hMin Ha hHa) (by norm_num)) (le_max_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Real.sqrt 2 / Real.pi ^ 2)
    linarith [show (2 * Real.sqrt 2 / Real.pi ^ 2) * (3 * Re_E Λ₁ Ha_star) =
      (6 * Real.sqrt 2 / Real.pi ^ 2) * Re_E Λ₁ Ha_star by ring]
  exact ⟨Ha_star, hHa_nn, hEq, hUniq, hHa_open, hMin, hStrictMin, hKmin, hKbound⟩

/-- **Theorem 3 Item (ii) large-`Ha` bound `3.87 (1 - ϱ)_+²` and `27 √2 / π²` asymptotic upper bound:**
proves `27 √2 / π² < 3.87`, the explicit finite-`Ha` bound `f_turb - f_lam ≤ 3.87 (1 - ϱ)_+²`
for all `Ha ≥ 3000`, and the `Ha → ∞` asymptotic upper bound with constant `27 √2 / π²`. -/
theorem theorem3_item_ii_large_Ha {V : Type*} [AddCommGroup V] [Module ℝ V] :
    (27 * Real.sqrt 2 / Real.pi ^ 2 < (3.87 : ℝ)) ∧
    (∀ (F : HartmannChannelFlow V),
      (3000 : ℝ) ≤ F.Ha →
      F.f_turb - f_lam F.Re F.Ha ≤ (3.87 : ℝ) * (max 0 (1 - Re_E F.Λ₁ F.Ha / F.Re)) ^ 2) ∧
    (∀ ε > 0, ∃ Ha₀ : ℝ, 0 ≤ Ha₀ ∧
      ∀ (F : HartmannChannelFlow V),
        Ha₀ ≤ F.Ha →
        F.f_turb - f_lam F.Re F.Ha ≤
          (27 * Real.sqrt 2 / Real.pi ^ 2 + ε) * (max 0 (1 - Re_E F.Λ₁ F.Ha / F.Re)) ^ 2) := by
  have hpi_lo : (3.14159265 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (3.14159266 : ℝ) := by linarith [Real.pi_lt_d20]
  have hs2_hi : Real.sqrt 2 < 1.4142136 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hconst_lt : 27 * Real.sqrt 2 / Real.pi ^ 2 < (3.86883 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    have hpi2 : (3.14159265 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith [Real.pi_pos]
    nlinarith [Real.sqrt_nonneg 2]
  have hK_lower : ∀ (F : HartmannChannelFlow V),
      (1 : ℝ) ≤ F.Ha → (1.7 : ℝ) * (F.Ha - 1) ≤ hartmannK F.Λ₁ F.Re F.Ha := by
    intro F hHa1
    have hK_ge : (12 * F.Λ₁ / Real.pi ^ 2) * (F.Ha - Real.tanh F.Ha) ≤ hartmannK F.Λ₁ F.Re F.Ha := by
      unfold hartmannK
      have h1 : 3 * (Real.sqrt 2 * F.Λ₁ * (F.Ha - Real.tanh F.Ha)) ≤ max F.Re (3 * Re_E F.Λ₁ F.Ha) :=
        le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) (le_max_right _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Real.sqrt 2 / Real.pi ^ 2)
      have hL : (2 * Real.sqrt 2 / Real.pi ^ 2) * (3 * (Real.sqrt 2 * F.Λ₁ * (F.Ha - Real.tanh F.Ha))) =
          (12 * F.Λ₁ / Real.pi ^ 2) * (F.Ha - Real.tanh F.Ha) := by
        have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
        field_simp; rw [hs2]; ring
      linarith
    have htanh_lt1 : Real.tanh F.Ha < 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq]
      linarith [Real.exp_pos (-F.Ha)]
    have hcoef : (1.7 : ℝ) ≤ 12 * F.Λ₁ / Real.pi ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have hpi2 : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
      nlinarith [F.hΛ₁_lo]
    have hsub_le : F.Ha - 1 ≤ F.Ha - Real.tanh F.Ha := by linarith
    have h1 : (1.7 : ℝ) * (F.Ha - 1) ≤ (12 * F.Λ₁ / Real.pi ^ 2) * (F.Ha - Real.tanh F.Ha) :=
      mul_le_mul hcoef hsub_le (by linarith) (by positivity)
    linarith
  have hpsi_le : ∀ ϱ : ℝ, frictionPsi ϱ ≤ (27 / 4 : ℝ) * (max 0 (1 - ϱ)) ^ 2 := by
    intro ϱ
    unfold frictionPsi
    by_cases h1 : ϱ ≤ 1 / 3
    · simp only [h1, ↓reduceIte]
      have hm : 2 / 3 ≤ max 0 (1 - ϱ) := le_trans (by linarith) (le_max_right _ _)
      nlinarith
    · simp only [h1, ↓reduceIte]
      by_cases h2 : ϱ < 1
      · simp only [h2, ↓reduceIte]
        rw [max_eq_right (show (0 : ℝ) ≤ 1 - ϱ by linarith)]
        nlinarith [sq_nonneg (1 - ϱ)]
      · simp only [h2, ↓reduceIte]
        rw [max_eq_left (show 1 - ϱ ≤ (0 : ℝ) by linarith)]
        norm_num
  have hquad_K : ∀ (F : HartmannChannelFlow V),
      F.f_turb - f_lam F.Re F.Ha ≤
        (27 * Real.sqrt 2 / Real.pi ^ 2) * (1 + 1 / (2 * hartmannK F.Λ₁ F.Re F.Ha)) ^ 3 *
          (max 0 (1 - Re_E F.Λ₁ F.Ha / F.Re)) ^ 2 := by
    intro F
    have hencl := (theorem3_hartmann_friction_enclosure F).2.1
    have hK_pos : 0 < hartmannK F.Λ₁ F.Re F.Ha := lt_trans (by norm_num) (hartmannK_ge_Kmin F.hHa F.hΛ₁_lo)
    have h1 := mul_le_mul_of_nonneg_left (hpsi_le (Re_E F.Λ₁ F.Ha / F.Re))
      (by positivity : 0 ≤ (4 * Real.sqrt 2 / Real.pi ^ 2) * (1 + 1 / (2 * hartmannK F.Λ₁ F.Re F.Ha)) ^ 3)
    have hrew : (4 * Real.sqrt 2 / Real.pi ^ 2) * (1 + 1 / (2 * hartmannK F.Λ₁ F.Re F.Ha)) ^ 3 *
        ((27 / 4 : ℝ) * (max 0 (1 - Re_E F.Λ₁ F.Ha / F.Re)) ^ 2) =
        (27 * Real.sqrt 2 / Real.pi ^ 2) * (1 + 1 / (2 * hartmannK F.Λ₁ F.Re F.Ha)) ^ 3 *
          (max 0 (1 - Re_E F.Λ₁ F.Ha / F.Re)) ^ 2 := by ring
    linarith
  refine ⟨by linarith, ?_, ?_⟩
  · intro F hHa3000
    have hK_ge : (5000 : ℝ) ≤ hartmannK F.Λ₁ F.Re F.Ha := by
      have := hK_lower F (by linarith)
      linarith
    have hinv : 1 / (2 * hartmannK F.Λ₁ F.Re F.Ha) ≤ 1 / (2 * 5000 : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    have hcube : (1 + 1 / (2 * hartmannK F.Λ₁ F.Re F.Ha)) ^ 3 ≤ (1 + 1 / (10000 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    have hcoef : (27 * Real.sqrt 2 / Real.pi ^ 2) * (1 + 1 / (2 * hartmannK F.Λ₁ F.Re F.Ha)) ^ 3 ≤ 3.87 := by
      have hprod := mul_le_mul hconst_lt.le hcube (by positivity) (by norm_num)
      have hnum : (3.86883 : ℝ) * (1 + 1 / (10000 : ℝ)) ^ 3 ≤ 3.87 := by norm_num
      linarith
    have hq := hquad_K F
    have hm := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (max 0 (1 - Re_E F.Λ₁ F.Ha / F.Re)))
    linarith
  · intro ε hε
    let K₀ : ℝ := max 1 (12 / ε)
    have hK₀_pos : 0 < K₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨1 + K₀ / 1.7, by positivity, ?_⟩
    intro F hHa
    have hK_ge : K₀ ≤ hartmannK F.Λ₁ F.Re F.Ha := by
      have hlow := hK_lower F (by linarith [show 0 ≤ K₀ / 1.7 by positivity])
      have hmul : K₀ ≤ 1.7 * (F.Ha - 1) := by
        have h1 : 1.7 * (K₀ / 1.7) = K₀ := by ring
        linarith
      linarith
    have hK_ge1 : (1 : ℝ) ≤ hartmannK F.Λ₁ F.Re F.Ha := le_trans (le_max_left _ _) hK_ge
    have hK_pos : 0 < hartmannK F.Λ₁ F.Re F.Ha := by linarith
    set K := hartmannK F.Λ₁ F.Re F.Ha
    have hcube_sub : (1 + 1 / (2 * K)) ^ 3 - 1 ≤ 3 / K := by
      have hK_inv : 1 / K ≤ 1 := (div_le_one hK_pos).mpr hK_ge1
      have hK_inv2 : 1 / K ^ 2 ≤ 1 / K := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hK_pos) hK_pos]; nlinarith
      have hK_inv3 : 1 / K ^ 3 ≤ 1 / K := by
        rw [div_le_div_iff₀ (pow_pos hK_pos 3) hK_pos]; nlinarith
      have hexp : (1 + 1 / (2 * K)) ^ 3 - 1 =
          (3 / 2 : ℝ) * (1 / K) + (3 / 4 : ℝ) * (1 / K ^ 2) + (1 / 8 : ℝ) * (1 / K ^ 3) := by
        field_simp [hK_pos.ne']; ring
      have h3K_eq : 3 / K = 3 * (1 / K) := by ring
      rw [hexp, h3K_eq]; nlinarith [show 0 < 1 / K by positivity]
    have h12K : 12 / K ≤ ε := by
      have h1 : 12 / ε ≤ K := le_trans (le_max_right _ _) hK_ge
      rw [div_le_iff₀ hK_pos]
      have := (div_le_iff₀ hε).mp h1
      linarith
    have hcoef : (27 * Real.sqrt 2 / Real.pi ^ 2) * (1 + 1 / (2 * K)) ^ 3 ≤
        27 * Real.sqrt 2 / Real.pi ^ 2 + ε := by
      have h1 : (27 * Real.sqrt 2 / Real.pi ^ 2) * ((1 + 1 / (2 * K)) ^ 3 - 1) ≤ 4 * (3 / K) :=
        mul_le_mul (by linarith) hcube_sub (by
          have : (1 : ℝ) ≤ 1 + 1 / (2 * K) := by linarith [show 0 < 1 / (2 * K) by positivity]
          have : (1 : ℝ) ^ 3 ≤ (1 + 1 / (2 * K)) ^ 3 := pow_le_pow_left₀ zero_le_one this 3
          linarith) (by norm_num)
      linarith [show 4 * (3 / K) = 12 / K by ring]
    have hq := hquad_K F
    have hm := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (max 0 (1 - Re_E F.Λ₁ F.Ha / F.Re)))
    linarith

/-- **Theorem 3 Item (iii) high-`Re` plateau (`0.5732` and `4 √2 / π²` asymptotic upper bound):**
proves `0.5731 < 4 √2 / π² < 0.5732`, the uniform finite-`Re` upper bound
`f_turb ≤ f_lam + (4 √2 / π²)(1 + π² / (4 √2 Re))³`, the explicit `0.5732` plateau for
`Re ≥ 75000`, and the `Re / Re_E(Ha) → ∞` asymptotic upper bound with constant `4 √2 / π²`. -/
theorem theorem3_item_iii_high_Re_plateau {V : Type*} [AddCommGroup V] [Module ℝ V] :
    ((0.5731 : ℝ) < 4 * Real.sqrt 2 / Real.pi ^ 2 ∧ 4 * Real.sqrt 2 / Real.pi ^ 2 < 0.5732) ∧
    (∀ (F : HartmannChannelFlow V),
      F.f_turb ≤ f_lam F.Re F.Ha +
        (4 * Real.sqrt 2 / Real.pi ^ 2) * (1 + Real.pi ^ 2 / (4 * Real.sqrt 2 * F.Re)) ^ 3) ∧
    (∀ (F : HartmannChannelFlow V),
      (75000 : ℝ) ≤ F.Re → F.f_turb ≤ f_lam F.Re F.Ha + 0.5732) ∧
    (∀ ε > 0, ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ (F : HartmannChannelFlow V),
        R₀ ≤ F.Re / Re_E F.Λ₁ F.Ha →
        F.f_turb ≤ f_lam F.Re F.Ha + 4 * Real.sqrt 2 / Real.pi ^ 2 + ε) := by
  have hpi_lo : (3.14159265 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (3.14159266 : ℝ) := by linarith [Real.pi_lt_d20]
  have hs2_lo : (1.4142135 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_hi : Real.sqrt 2 < 1.4142136 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hc_lo : (0.5731 : ℝ) < 4 * Real.sqrt 2 / Real.pi ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    have hpi2 : Real.pi ^ 2 < (3.14159266 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
    nlinarith
  have hc_hi : 4 * Real.sqrt 2 / Real.pi ^ 2 < (0.5731592 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    have hpi2 : (3.14159265 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith [Real.pi_pos]
    nlinarith [Real.sqrt_nonneg 2]
  have hpsi_le1 : ∀ ϱ : ℝ, frictionPsi ϱ ≤ 1 := by
    intro ϱ
    unfold frictionPsi
    by_cases h1 : ϱ ≤ 1 / 3
    · simp only [h1, ↓reduceIte]; exact le_rfl
    · simp only [h1, ↓reduceIte]
      by_cases h2 : ϱ < 1
      · simp only [h2, ↓reduceIte]
        have hid : 4 - 27 * ϱ * (1 - ϱ) ^ 2 = (3 * ϱ - 1) ^ 2 * (4 - 3 * ϱ) := by ring
        have hnn : 0 ≤ (3 * ϱ - 1) ^ 2 * (4 - 3 * ϱ) := mul_nonneg (sq_nonneg _) (by linarith)
        linarith
      · simp only [h2, ↓reduceIte]; exact zero_le_one
  have hUnif : ∀ (F : HartmannChannelFlow V),
      F.f_turb ≤ f_lam F.Re F.Ha +
        (4 * Real.sqrt 2 / Real.pi ^ 2) * (1 + Real.pi ^ 2 / (4 * Real.sqrt 2 * F.Re)) ^ 3 := by
    intro F
    have hencl := (theorem3_hartmann_friction_enclosure F).2.1
    have hK_ge : (2 * Real.sqrt 2 / Real.pi ^ 2) * F.Re ≤ hartmannK F.Λ₁ F.Re F.Ha := by
      unfold hartmannK
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    have hK_pos : 0 < hartmannK F.Λ₁ F.Re F.Ha := lt_of_lt_of_le (by positivity [F.hRe]) hK_ge
    have hinv : 1 / (2 * hartmannK F.Λ₁ F.Re F.Ha) ≤ Real.pi ^ 2 / (4 * Real.sqrt 2 * F.Re) := by
      have hEq : 1 / (2 * ((2 * Real.sqrt 2 / Real.pi ^ 2) * F.Re)) = Real.pi ^ 2 / (4 * Real.sqrt 2 * F.Re) := by
        have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hRe : F.Re ≠ 0 := F.hRe.ne'
        field_simp; ring
      rw [← hEq]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity [F.hRe]) (by linarith)
    have hcube : (1 + 1 / (2 * hartmannK F.Λ₁ F.Re F.Ha)) ^ 3 ≤
        (1 + Real.pi ^ 2 / (4 * Real.sqrt 2 * F.Re)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    have hstep1 : (4 * Real.sqrt 2 / Real.pi ^ 2) * frictionPsi (Re_E F.Λ₁ F.Ha / F.Re) *
        (1 + 1 / (2 * hartmannK F.Λ₁ F.Re F.Ha)) ^ 3 ≤
        (4 * Real.sqrt 2 / Real.pi ^ 2) * (1 + Real.pi ^ 2 / (4 * Real.sqrt 2 * F.Re)) ^ 3 := by
      have h1 : frictionPsi (Re_E F.Λ₁ F.Ha / F.Re) * (1 + 1 / (2 * hartmannK F.Λ₁ F.Re F.Ha)) ^ 3 ≤
          1 * (1 + Real.pi ^ 2 / (4 * Real.sqrt 2 * F.Re)) ^ 3 :=
        mul_le_mul (hpsi_le1 _) hcube (by positivity) zero_le_one
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * Real.sqrt 2 / Real.pi ^ 2)
      linarith
    linarith
  refine ⟨⟨hc_lo, by linarith⟩, hUnif, ?_, ?_⟩
  · intro F hRe75
    have h1 := hUnif F
    have hterm : Real.pi ^ 2 / (4 * Real.sqrt 2 * F.Re) ≤ (3.141593 : ℝ) ^ 2 / (4 * 1.414213 * 75000) := by
      have hpi2 : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
      exact div_le_div₀ (by norm_num) hpi2.le (by norm_num) (by nlinarith)
    have hcube : (1 + Real.pi ^ 2 / (4 * Real.sqrt 2 * F.Re)) ^ 3 ≤
        (1 + (3.141593 : ℝ) ^ 2 / (4 * 1.414213 * 75000)) ^ 3 :=
      pow_le_pow_left₀ (by positivity [F.hRe]) (by linarith) 3
    have hprod := mul_le_mul hc_hi.le hcube (by positivity [F.hRe]) (by norm_num)
    have hnum : (0.5731592 : ℝ) * (1 + (3.141593 : ℝ) ^ 2 / (4 * 1.414213 * 75000)) ^ 3 ≤ 0.5732 := by norm_num
    linarith
  · intro ε hε
    let K₀ : ℝ := max 1 (3 / ε)
    refine ⟨4 * K₀, by positivity [show (0 : ℝ) < K₀ from lt_of_lt_of_le zero_lt_one (le_max_left _ _)], ?_⟩
    intro F hratio
    have hReE_pos : 0 < Re_E F.Λ₁ F.Ha := by
      refine lt_of_lt_of_le ?_ (le_max_left _ _)
      have hM_pos : 0 < hartmannM F.Ha := lt_of_lt_of_le (by norm_num) (hartmannM_ge_three F.hHa)
      positivity
    have hReE_lb : (0.89105 : ℝ) < (6 * Real.sqrt 2 / Real.pi ^ 2) * Re_E F.Λ₁ F.Ha := by
      have hK0 := hartmannK_ge_Kmin (Re := 0) F.hHa F.hΛ₁_lo
      unfold hartmannK at hK0
      rw [max_eq_right (by linarith : (0 : ℝ) ≤ 3 * Re_E F.Λ₁ F.Ha)] at hK0
      linarith [show (2 * Real.sqrt 2 / Real.pi ^ 2) * (3 * Re_E F.Λ₁ F.Ha) =
        (6 * Real.sqrt 2 / Real.pi ^ 2) * Re_E F.Λ₁ F.Ha by ring]
    have hK_ge : K₀ ≤ hartmannK F.Λ₁ F.Re F.Ha := by
      have hRe_ge : 4 * K₀ * Re_E F.Λ₁ F.Ha ≤ F.Re := (le_div_iff₀ hReE_pos).mp hratio
      have h1 : (2 * Real.sqrt 2 / Real.pi ^ 2) * (4 * K₀ * Re_E F.Λ₁ F.Ha) ≤ hartmannK F.Λ₁ F.Re F.Ha := by
        unfold hartmannK
        exact mul_le_mul_of_nonneg_left (le_trans hRe_ge (le_max_left _ _)) (by positivity)
      have h2 : K₀ ≤ (2 * Real.sqrt 2 / Real.pi ^ 2) * (4 * K₀ * Re_E F.Λ₁ F.Ha) := by
        have hrew : (2 * Real.sqrt 2 / Real.pi ^ 2) * (4 * K₀ * Re_E F.Λ₁ F.Ha) =
            K₀ * ((4 / 3 : ℝ) * ((6 * Real.sqrt 2 / Real.pi ^ 2) * Re_E F.Λ₁ F.Ha)) := by ring
        rw [hrew]
        have hgt1 : (1 : ℝ) ≤ (4 / 3 : ℝ) * ((6 * Real.sqrt 2 / Real.pi ^ 2) * Re_E F.Λ₁ F.Ha) := by linarith
        nlinarith [show (0 : ℝ) < K₀ from lt_of_lt_of_le zero_lt_one (le_max_left _ _)]
      linarith
    have hK_ge1 : (1 : ℝ) ≤ hartmannK F.Λ₁ F.Re F.Ha := le_trans (le_max_left _ _) hK_ge
    have hK_pos : 0 < hartmannK F.Λ₁ F.Re F.Ha := by linarith
    set K := hartmannK F.Λ₁ F.Re F.Ha
    have hcube_sub : (1 + 1 / (2 * K)) ^ 3 - 1 ≤ 3 / K := by
      have hK_inv : 1 / K ≤ 1 := (div_le_one hK_pos).mpr hK_ge1
      have hK_inv2 : 1 / K ^ 2 ≤ 1 / K := by rw [div_le_div_iff₀ (sq_pos_of_pos hK_pos) hK_pos]; nlinarith
      have hK_inv3 : 1 / K ^ 3 ≤ 1 / K := by rw [div_le_div_iff₀ (pow_pos hK_pos 3) hK_pos]; nlinarith
      have hexp : (1 + 1 / (2 * K)) ^ 3 - 1 =
          (3 / 2 : ℝ) * (1 / K) + (3 / 4 : ℝ) * (1 / K ^ 2) + (1 / 8 : ℝ) * (1 / K ^ 3) := by
        field_simp [hK_pos.ne']; ring
      have h3K_eq : 3 / K = 3 * (1 / K) := by ring
      rw [hexp, h3K_eq]; nlinarith [show 0 < 1 / K by positivity]
    have h3K : 3 / K ≤ ε := by
      have h1 : 3 / ε ≤ K := le_trans (le_max_right _ _) hK_ge
      rw [div_le_iff₀ hK_pos]
      have := (div_le_iff₀ hε).mp h1
      linarith
    have hencl := (theorem3_hartmann_friction_enclosure F).2.1
    have hstep1 : (4 * Real.sqrt 2 / Real.pi ^ 2) * frictionPsi (Re_E F.Λ₁ F.Ha / F.Re) * (1 + 1 / (2 * K)) ^ 3 ≤
        (4 * Real.sqrt 2 / Real.pi ^ 2) * (1 + 1 / (2 * K)) ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_right (hpsi_le1 (Re_E F.Λ₁ F.Ha / F.Re)) (by positivity : 0 ≤ (1 + 1 / (2 * K)) ^ 3)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * Real.sqrt 2 / Real.pi ^ 2)
      linarith
    have hstep2 : (4 * Real.sqrt 2 / Real.pi ^ 2) * ((1 + 1 / (2 * K)) ^ 3 - 1) ≤ 1 * (3 / K) :=
      mul_le_mul (by linarith) hcube_sub (by
        have : (1 : ℝ) ≤ 1 + 1 / (2 * K) := by linarith [show 0 < 1 / (2 * K) by positivity]
        have : (1 : ℝ) ^ 3 ≤ (1 + 1 / (2 * K)) ^ 3 := pow_le_pow_left₀ zero_le_one this 3
        linarith) zero_le_one
    linarith

end LiquidMetalMHD
