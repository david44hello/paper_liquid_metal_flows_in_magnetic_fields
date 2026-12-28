-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LiquidMetalMHD.Defs

/-!
# LiquidMetalMHD.Proofs.AnalyticFoundations — Pure-Mathlib Analytical Building Blocks

Self-contained proofs in pure Mathlib `v4.37.1` of analytical tools used across the library or
proved as supporting pieces:
1. Operator inversion antitonicity for positive self-adjoint bounded operators with bounded
   right inverses on a real Hilbert space (`loewner_inv_antitone_of_form`) and positive
   self-adjoint Cauchy–Schwarz (`pos_selfAdjoint_cauchy_schwarz`).
2. 1D second-order elliptic maximum and minimum principles (`elliptic_max_principle_1d`,
   `elliptic_min_principle_1d`, for `a < b`, continuity on `[a, b]`, positive coefficient,
   endpoint sign, twice differentiable in the interior, and the appropriate differential
   inequality).
3. Elementary hyperbolic monotonicity (`s / sinh s`, `s coth(s/2)`) and the cotangent gap
   inequality `coth α - α / sinh² α < 1` for `α > 0` (`coth_sub_div_sinh_sq_lt_one`).
4. Exact 1D FTC definite integrals under positive length/cutoff hypotheses and `b ≠ 0`
   (polynomial, hyperbolic, and trigonometric profiles).
5. Certified alternating-series zero bracket for `J₀` (`0 < J₀(x)` on `[0, 2.404825]` and
   `J₀(2.404826) < 0`, certifying a zero `j₀₁ ∈ (2.404825, 2.404826)` and excluding positive
   zeros on `[0, 2.404825]`, with `1.445795 < j₀₁² / 4 < 1.445798`).
-/

@[expose] public section

noncomputable section

namespace LiquidMetalMHD

open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace BigOperators

/-! ## 1. Operator Inversion Monotonicity (`EXT-3`) -/

/-- **Square-root-free Heinz–Löwner operator inversion antitonicity (`EXT-3`):**
if positive self-adjoint operators `A_op, Ared_op` with right inverses `A_inv, Ared_inv`
satisfy `⟪x, Ared_op x⟫ ≤ ⟪x, A_op x⟫` for all `x`, then `⟪x, A_inv x⟫ ≤ ⟪x, Ared_inv x⟫`. -/
theorem loewner_inv_antitone_of_form {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    {A_op Ared_op A_inv Ared_inv : H →L[ℝ] H}
    (hAred_sa : IsSelfAdjoint Ared_op)
    (hAred_pos : ∀ x : H, 0 ≤ ⟪x, Ared_op x⟫)
    (hA_right : ∀ x : H, A_op (A_inv x) = x)
    (hAred_right : ∀ x : H, Ared_op (Ared_inv x) = x)
    (hDom : ∀ x : H, ⟪x, Ared_op x⟫ ≤ ⟪x, A_op x⟫)
    (x : H) :
    ⟪x, A_inv x⟫ ≤ ⟪x, Ared_inv x⟫ := by
  set u := A_inv x
  set v := Ared_inv x
  have hnn : 0 ≤ ⟪u - v, Ared_op (u - v)⟫ := hAred_pos (u - v)
  have hsym : ∀ a b : H, ⟪a, Ared_op b⟫ = ⟪Ared_op a, b⟫ := by
    intro a b
    exact ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hAred_sa) a b).symm
  have hexp : ⟪u - v, Ared_op (u - v)⟫ =
      ⟪u, Ared_op u⟫ - 2 * ⟪u, Ared_op v⟫ + ⟪v, Ared_op v⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    have hvu : ⟪v, Ared_op u⟫ = ⟪u, Ared_op v⟫ := by
      rw [hsym v u, real_inner_comm]
    linarith
  have hu : ⟪u, Ared_op u⟫ ≤ ⟪u, x⟫ := by
    have := hDom u
    rwa [hA_right x] at this
  have huv : ⟪u, Ared_op v⟫ = ⟪u, x⟫ := by rw [hAred_right x]
  have hvv : ⟪v, Ared_op v⟫ = ⟪v, x⟫ := by rw [hAred_right x]
  rw [hexp, huv, hvv] at hnn
  have hc1 : ⟪x, u⟫ = ⟪u, x⟫ := real_inner_comm u x
  have hc2 : ⟪x, v⟫ = ⟪v, x⟫ := real_inner_comm v x
  linarith

/-- Positive self-adjoint Cauchy–Schwarz inequality `⟪x, T y⟫² ≤ ⟪x, T x⟫ ⟪y, T y⟫`. -/
theorem pos_selfAdjoint_cauchy_schwarz {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    {T : H →L[ℝ] H} (hT_sa : IsSelfAdjoint T) (hT_pos : ∀ z : H, 0 ≤ ⟪z, T z⟫) (x y : H) :
    ⟪x, T y⟫ ^ 2 ≤ ⟪x, T x⟫ * ⟪y, T y⟫ := by
  have hsym : ∀ a b : H, ⟪a, T b⟫ = ⟪b, T a⟫ := by
    intro a b
    have hs : ⟪T a, b⟫ = ⟪a, T b⟫ := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT_sa) a b
    rw [← hs, real_inner_comm]
  have hquad : ∀ t : ℝ, 0 ≤ ⟪x + t • y, T (x + t • y)⟫ := fun t => hT_pos _
  have hexp : ∀ t : ℝ, ⟪x + t • y, T (x + t • y)⟫ =
      ⟪x, T x⟫ + 2 * t * ⟪x, T y⟫ + t ^ 2 * ⟪y, T y⟫ := by
    intro t
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hsym y x]
    ring
  by_cases hy : ⟪y, T y⟫ = 0
  · have hlin : ∀ t : ℝ, 0 ≤ ⟪x, T x⟫ + 2 * t * ⟪x, T y⟫ := by
      intro t; have := hquad t; rw [hexp t, hy, mul_zero, add_zero] at this; exact this
    have hxy : ⟪x, T y⟫ = 0 := by
      by_contra hne
      have h1 := hlin (-(⟪x, T x⟫ + 1) / (2 * ⟪x, T y⟫))
      have hmul : 2 * (-(⟪x, T x⟫ + 1) / (2 * ⟪x, T y⟫)) * ⟪x, T y⟫ = -(⟪x, T x⟫ + 1) := by
        field_simp
      linarith
    rw [hxy, hy]; norm_num
  · have hy_pos : 0 < ⟪y, T y⟫ := lt_of_le_of_ne (hT_pos y) (Ne.symm hy)
    have hmin := hquad (-⟪x, T y⟫ / ⟪y, T y⟫)
    rw [hexp] at hmin
    have hsimp : ⟪x, T x⟫ + 2 * (-⟪x, T y⟫ / ⟪y, T y⟫) * ⟪x, T y⟫ +
        (-⟪x, T y⟫ / ⟪y, T y⟫) ^ 2 * ⟪y, T y⟫ =
        (⟪x, T x⟫ * ⟪y, T y⟫ - ⟪x, T y⟫ ^ 2) / ⟪y, T y⟫ := by
      field_simp; ring
    rw [hsimp, div_nonneg_iff] at hmin
    rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-! ## 2. 1D Second-Order Elliptic Maximum and Minimum Principles (`EXT-7`) -/

/-- At an interior local maximum `x₀` of a twice-differentiable function `v`,
`v'(x₀) = 0` and `v''(x₀) ≤ 0`. -/
lemma deriv_deriv_nonpos_of_isLocalMax {v : ℝ → ℝ} {x₀ : ℝ}
    (hmax : IsLocalMax v x₀)
    (hdd : DifferentiableAt ℝ (deriv v) x₀)
    (hd_near : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ v x) :
    deriv v x₀ = 0 ∧ deriv (deriv v) x₀ ≤ 0 := by
  have h1 : deriv v x₀ = 0 := hmax.deriv_eq_zero
  refine ⟨h1, ?_⟩
  by_contra hpos
  push Not at hpos
  have hslope := hdd.hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope_zero] at hslope
  have hnhds : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < t⁻¹ • (deriv v (x₀ + t) - deriv v x₀) :=
    hslope.eventually (lt_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hnhds
  have hmax_ev : ∀ᶠ x in 𝓝 x₀, v x ≤ v x₀ := hmax
  rw [Metric.eventually_nhds_iff] at hmax_ev hd_near
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hmax_ev
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := hd_near
  set ε := min (min δ₁ δ₂) δ₃ / 2
  have hε_pos : 0 < ε := by positivity
  have hε_def : ε = min (min δ₁ δ₂) δ₃ / 2 := rfl
  have hε_lt₁ : ε < δ₁ := by
    have : min (min δ₁ δ₂) δ₃ ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have hε_lt₂ : ε < δ₂ := by
    have : min (min δ₁ δ₂) δ₃ ≤ δ₂ := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  have hε_lt₃ : ε < δ₃ := by
    have : min (min δ₁ δ₂) δ₃ ≤ δ₃ := min_le_right _ _
    linarith
  have hcont : ContinuousOn v (Icc x₀ (x₀ + ε)) := fun x hx => by
    have hdist : dist x x₀ < δ₃ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
    exact (hδ₃ hdist).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ v (Ioo x₀ (x₀ + ε)) := fun x hx => by
    have hdist : dist x x₀ < δ₃ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
    exact (hδ₃ hdist).differentiableWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope v (by linarith : x₀ < x₀ + ε) hcont hdiff
  have hvc_le : v (x₀ + ε) ≤ v x₀ := by
    apply hδ₂
    rw [Real.dist_eq]; simp [abs_of_pos hε_pos, hε_lt₂]
  have hslope_le : (v (x₀ + ε) - v x₀) / ((x₀ + ε) - x₀) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hderiv_pos : 0 < deriv v c := by
    have ht_pos : 0 < c - x₀ := by linarith [hc_mem.1]
    have ht_dist : dist (c - x₀) 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; linarith [hc_mem.2]
    have hq := hδ₁ ht_dist ht_pos.ne'
    simp only [smul_eq_mul, add_sub_cancel, h1, sub_zero] at hq
    nlinarith [inv_pos.mpr ht_pos]
  linarith

/-- **1D Second-Order Elliptic Maximum Principle (`EXT-7`):**
if `v` is continuous on `[a, b]`, twice differentiable on `(a, b)`, `v(a) ≤ 0`, `v(b) ≤ 0`,
and `c * v(x) ≤ v''(x)` on `(a, b)` with `c > 0`, then `v(x) ≤ 0` for all `x ∈ [a, b]`. -/
theorem elliptic_max_principle_1d {a b c : ℝ} (hab : a < b) (hc : 0 < c) {v : ℝ → ℝ}
    (hcont : ContinuousOn v (Icc a b))
    (hd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ v x)
    (hdd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (deriv v) x)
    (ha : v a ≤ 0) (hb : v b ≤ 0)
    (hode : ∀ x ∈ Ioo a b, c * v x ≤ deriv (deriv v) x) :
    ∀ x ∈ Icc a b, v x ≤ 0 := by
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hcont
  intro x hx
  refine le_trans (hx₀_max hx) ?_
  by_cases hxa : x₀ = a
  · rwa [hxa]
  · by_cases hxb : x₀ = b
    · rwa [hxb]
    · have hx₀_int : x₀ ∈ Ioo a b :=
        ⟨lt_of_le_of_ne hx₀_mem.1 (Ne.symm hxa), lt_of_le_of_ne hx₀_mem.2 hxb⟩
      have hloc : IsLocalMax v x₀ := by
        filter_upwards [Ioo_mem_nhds hx₀_int.1 hx₀_int.2] with y hy
        exact hx₀_max ⟨hy.1.le, hy.2.le⟩
      have hd_near : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ v y := by
        filter_upwards [Ioo_mem_nhds hx₀_int.1 hx₀_int.2] with y hy
        exact hd y hy
      have h2 := (deriv_deriv_nonpos_of_isLocalMax hloc (hdd x₀ hx₀_int) hd_near).2
      have h1 := hode x₀ hx₀_int
      nlinarith

/-- **1D Second-Order Elliptic Minimum Principle (`EXT-7`):**
if `v(a) ≥ 0`, `v(b) ≥ 0`, and `-v''(x) + c * v(x) ≥ 0` on `(a, b)` with `c > 0`,
then `v(x) ≥ 0` on `[a, b]`. -/
theorem elliptic_min_principle_1d {a b c : ℝ} (hab : a < b) (hc : 0 < c) {v : ℝ → ℝ}
    (hcont : ContinuousOn v (Icc a b))
    (hd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ v x)
    (hdd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (deriv v) x)
    (ha : 0 ≤ v a) (hb : 0 ≤ v b)
    (hode : ∀ x ∈ Ioo a b, 0 ≤ -deriv (deriv v) x + c * v x) :
    ∀ x ∈ Icc a b, 0 ≤ v x := by
  have hneg : ∀ x ∈ Icc a b, (-v) x ≤ 0 := by
    apply elliptic_max_principle_1d hab hc hcont.neg
    · intro x hx; exact (hd x hx).neg
    · intro x hx
      have hEq : deriv (-v) =ᶠ[𝓝 x] -(deriv v) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y _
        exact deriv.neg
      exact (hdd x hx).neg.congr_of_eventuallyEq hEq
    · simpa using ha
    · simpa using hb
    · intro x hx
      have hEq : deriv (-v) =ᶠ[𝓝 x] -(deriv v) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y _
        exact deriv.neg
      have h2 : deriv (deriv (-v)) x = -deriv (deriv v) x := by
        rw [Filter.EventuallyEq.deriv_eq hEq, deriv.neg]
      rw [h2]; simp only [Pi.neg_apply]; linarith [hode x hx]
  intro x hx
  have := hneg x hx
  simp only [Pi.neg_apply] at this
  linarith

/-! ## 3. Elementary Hyperbolic Inequalities and `eq:coth_gap` -/

lemma sinh_gt_self {x : ℝ} (hx : 0 < x) : x < Real.sinh x := by
  have hmean : ∀ t ∈ Ioo (0 : ℝ) x, 1 < deriv Real.sinh t := fun t ht => by
    rw [Real.deriv_sinh]
    have hexp1 : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht.1
    have hcosh : Real.cosh t = (Real.exp t + (Real.exp t)⁻¹) / 2 := by
      rw [Real.cosh_eq, Real.exp_neg]
    rw [hcosh]
    have hsq : 0 < (Real.exp t - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have hinv : Real.exp t + (Real.exp t)⁻¹ > 2 := by
      rw [gt_iff_lt, ← sub_pos]
      have : Real.exp t + (Real.exp t)⁻¹ - 2 = (Real.exp t - 1) ^ 2 / Real.exp t := by
        field_simp; ring
      rw [this]; positivity
    linarith
  obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope Real.sinh hx Real.continuous_sinh.continuousOn
    Real.differentiable_sinh.differentiableOn
  rw [Real.sinh_zero, sub_zero, sub_zero] at hce
  have hgt := hmean c hc
  rw [hce, lt_div_iff₀ hx] at hgt
  linarith

lemma sinh_lt_mul_cosh {x : ℝ} (hx : 0 < x) : Real.sinh x < x * Real.cosh x := by
  have h : 0 < x * Real.cosh x - Real.sinh x := by
    let g : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
    have hg0 : g 0 = 0 := by simp [g]
    have hg_deriv : ∀ t, HasDerivAt g (t * Real.sinh t) t := fun t => by
      have h1 : HasDerivAt (fun s => s * Real.cosh s) (1 * Real.cosh t + t * Real.sinh t) t :=
        (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
      have h2 := h1.sub (Real.hasDerivAt_sinh t)
      convert h2 using 1; ring
    obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope g (fun t => t * Real.sinh t) hx
      (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt) (fun t _ => hg_deriv t)
    rw [hg0, sub_zero, sub_zero] at hce
    have hcs : 0 < c * Real.sinh c := mul_pos hc.1 (Real.sinh_pos_iff.mpr hc.1)
    rw [hce, lt_div_iff₀ hx] at hcs
    simpa [g] using hcs
  linarith

/-- `s ↦ s / sinh s` is strictly decreasing on `(0, ∞)` (Step 1.6 item 2). -/
theorem div_sinh_strictAntiOn : StrictAntiOn (fun s => s / Real.sinh s) (Ioi 0) := by
  intro a ha b hb hab
  have hf : ∀ t ∈ Icc a b, HasDerivAt (fun s => s / Real.sinh s)
      ((Real.sinh t - t * Real.cosh t) / Real.sinh t ^ 2) t := fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    have hsh : Real.sinh t ≠ 0 := (Real.sinh_pos_iff.mpr ht0).ne'
    have hq := (hasDerivAt_id t).div (Real.hasDerivAt_sinh t) hsh
    convert hq using 1
    · ext s; simp [div_eq_mul_inv]
    · simp
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun s => s / Real.sinh s)
    (fun t => (Real.sinh t - t * Real.cosh t) / Real.sinh t ^ 2) hab
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => hf t ⟨ht.1.le, ht.2.le⟩)
  have hc0 : 0 < c := lt_trans ha hc.1
  have hneg : (Real.sinh c - c * Real.cosh c) / Real.sinh c ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by linarith [sinh_lt_mul_cosh hc0]) (sq_pos_of_pos (Real.sinh_pos_iff.mpr hc0))
  rw [hce, div_lt_iff₀ (sub_pos.mpr hab), zero_mul] at hneg
  linarith

/-- `s ↦ s * coth (s / 2)` is strictly increasing on `(0, ∞)` (Step 1.6 item 2). -/
theorem mul_coth_half_strictMonoOn : StrictMonoOn (fun s => s * Real.coth (s / 2)) (Ioi 0) := by
  intro a ha b hb hab
  dsimp only
  have hrew : ∀ s, s * Real.coth (s / 2) = s * Real.cosh (s / 2) / Real.sinh (s / 2) := fun s => by
    rw [Real.coth_eq_cosh_div_sinh]; ring
  rw [hrew a, hrew b]
  have hf : ∀ t ∈ Icc a b, HasDerivAt (fun s => s * Real.cosh (s / 2) / Real.sinh (s / 2))
      ((Real.sinh t - t) / (2 * Real.sinh (t / 2) ^ 2)) t := fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    have hsh : Real.sinh (t / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (half_pos ht0)).ne'
    have hlin : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := by
      have := (hasDerivAt_id t).div_const (2 : ℝ)
      simpa using this
    have hch_comp : HasDerivAt (fun s => Real.cosh (s / 2)) (Real.sinh (t / 2) * (1 / 2)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cosh (t / 2)).comp t hlin
    have hsh_comp : HasDerivAt (fun s => Real.sinh (s / 2)) (Real.cosh (t / 2) * (1 / 2)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sinh (t / 2)).comp t hlin
    have hnum : HasDerivAt (fun s => s * Real.cosh (s / 2))
        (1 * Real.cosh (t / 2) + t * (Real.sinh (t / 2) * (1 / 2))) t :=
      (hasDerivAt_id t).mul hch_comp
    have hden : HasDerivAt (fun s => Real.sinh (s / 2)) (Real.cosh (t / 2) * (1 / 2)) t :=
      hsh_comp
    have hq := hnum.div hden hsh
    convert hq using 1
    have h2 : Real.sinh t = 2 * Real.sinh (t / 2) * Real.cosh (t / 2) := by
      have := Real.sinh_two_mul (t / 2)
      rwa [mul_div_cancel₀ t two_ne_zero] at this
    have hpy : Real.cosh (t / 2) ^ 2 - Real.sinh (t / 2) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (t / 2)
    rw [h2]
    field_simp
    nlinarith [hpy]
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun s => s * Real.cosh (s / 2) / Real.sinh (s / 2))
    (fun t => (Real.sinh t - t) / (2 * Real.sinh (t / 2) ^ 2)) hab
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => hf t ⟨ht.1.le, ht.2.le⟩)
  have hc0 : 0 < c := lt_trans ha hc.1
  have hpos : 0 < (Real.sinh c - c) / (2 * Real.sinh (c / 2) ^ 2) :=
    div_pos (by linarith [sinh_gt_self hc0]) (by positivity [Real.sinh_pos_iff.mpr (half_pos hc0)])
  rw [hce, lt_div_iff₀ (sub_pos.mpr hab), zero_mul] at hpos
  linarith

/-- **Strict coth gap inequality (`eq:coth_gap`, Step 1.6):**
for all `α > 0`, `coth α - α / sinh² α = 1 - (2α - (1 - e^{-2α})) / (2 sinh² α) < 1`. -/
theorem coth_sub_div_sinh_sq_lt_one {α : ℝ} (hα : 0 < α) :
    Real.coth α - α / Real.sinh α ^ 2 < 1 := by
  have hsh_pos : 0 < Real.sinh α := Real.sinh_pos_iff.mpr hα
  have hsh_ne : Real.sinh α ≠ 0 := hsh_pos.ne'
  have h1 : 1 - Real.exp (-(2 * α)) < 2 * α := by
    have := Real.add_one_lt_exp (neg_ne_zero.mpr (by linarith : (2 * α) ≠ 0))
    linarith
  have hid : Real.coth α - α / Real.sinh α ^ 2 =
      1 - (2 * α - (1 - Real.exp (-(2 * α)))) / (2 * Real.sinh α ^ 2) := by
    rw [Real.coth_eq_cosh_div_sinh]
    have hch : Real.cosh α - Real.sinh α = Real.exp (-α) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    have hexp2 : Real.exp (-(2 * α)) = Real.exp (-α) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    have hprod : 2 * Real.sinh α * (Real.cosh α - Real.sinh α) = 1 - Real.exp (-(2 * α)) := by
      rw [hch, Real.sinh_eq, hexp2]
      have hmul : Real.exp α * Real.exp (-α) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith
    have hstep : (Real.cosh α * Real.sinh α - α) * 2 =
        Real.sinh α ^ 2 * 2 - (α * 2 - (1 - Real.exp (-(α * 2)))) := by
      rw [show -(α * 2) = -(2 * α) by ring]
      nlinarith [hprod]
    field_simp
    linarith
  rw [hid]
  have hpos : 0 < (2 * α - (1 - Real.exp (-(2 * α)))) / (2 * Real.sinh α ^ 2) :=
    div_pos (by linarith) (by positivity)
  linarith

/-! ## 4. Exact Definite Integrals for Theorems 1, 2, and 3 -/

/-- Exact boundary-layer kernel integral `∫₀^δ ((δ² - s²) / 2)² ds = (2/15) δ⁵` (Step 1.6). -/
theorem integral_delta_sq_sub_sq (δ : ℝ) :
    ∫ s in (0 : ℝ)..δ, ((δ ^ 2 - s ^ 2) / 2) ^ 2 = (2 / 15 : ℝ) * δ ^ 5 := by
  let F : ℝ → ℝ := fun s => (δ ^ 4 * s - (2 / 3 : ℝ) * δ ^ 2 * s ^ 3 + (1 / 5 : ℝ) * s ^ 5) / 4
  have hF : ∀ s ∈ uIcc (0 : ℝ) δ, HasDerivAt F (((δ ^ 2 - s ^ 2) / 2) ^ 2) s := fun s _ => by
    have h1 : HasDerivAt (fun x => δ ^ 4 * x - (2 / 3 : ℝ) * δ ^ 2 * x ^ 3 + (1 / 5 : ℝ) * x ^ 5)
        (δ ^ 4 * 1 - (2 / 3 : ℝ) * δ ^ 2 * (3 * s ^ 2) + (1 / 5 : ℝ) * (5 * s ^ 4)) s := by
      have ha : HasDerivAt (fun x => δ ^ 4 * x) (δ ^ 4 * 1) s := (hasDerivAt_id s).const_mul _
      have hb : HasDerivAt (fun x => (2 / 3 : ℝ) * δ ^ 2 * x ^ 3) ((2 / 3 : ℝ) * δ ^ 2 * (3 * s ^ 2)) s := by
        simpa using (hasDerivAt_pow 3 s).const_mul ((2 / 3 : ℝ) * δ ^ 2)
      have hc : HasDerivAt (fun x => (1 / 5 : ℝ) * x ^ 5) ((1 / 5 : ℝ) * (5 * s ^ 4)) s := by
        simpa using (hasDerivAt_pow 5 s).const_mul (1 / 5 : ℝ)
      exact (ha.sub hb).add hc
    convert h1.div_const 4 using 1; ring
  have hcont : Continuous fun s : ℝ => ((δ ^ 2 - s ^ 2) / 2) ^ 2 := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _)]
  simp only [F]; ring

/-- Exact sidewall deficit integral `∫₀¹ ((1 - t)² / 2)² dt = 1/20` (Step 2.3). -/
theorem integral_one_sub_sq_half_sq :
    ∫ t in (0 : ℝ)..1, ((1 - t) ^ 2 / 2) ^ 2 = 1 / 20 := by
  let F : ℝ → ℝ := fun t => -((1 - t) ^ 5 / 20)
  have hF : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (((1 - t) ^ 2 / 2) ^ 2) t := fun t _ => by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ 5) (5 * (1 - t) ^ 4 * (-1)) t :=
      (hasDerivAt_pow 5 (1 - t)).comp t h1
    convert (h2.div_const 20).neg using 1; ring
  have hcont : Continuous fun t : ℝ => ((1 - t) ^ 2 / 2) ^ 2 := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _)]
  simp only [F]; norm_num

/-- Exact Euler–Lagrange hyperbolic integral `∫₀^{L₀} (ℓ⁻¹ f² + ℓ (f')²) ds = coth(L₀ / ℓ)`
for `f(s) = sinh((L₀ - s) / ℓ) / sinh(L₀ / ℓ)` (Steps 2.3–2.4). -/
theorem integral_fringe_cutoff_energy {L_0 ℓ : ℝ} (hL0 : 0 < L_0) (hℓ : 0 < ℓ) :
    ∫ s in (0 : ℝ)..L_0,
      (ℓ⁻¹ * fringeCutoff L_0 ℓ s ^ 2 +
        ℓ * (-(Real.cosh ((L_0 - s) / ℓ) / (ℓ * Real.sinh (L_0 / ℓ)))) ^ 2) =
      Real.coth (L_0 / ℓ) := by
  have hsh_ne : Real.sinh (L_0 / ℓ) ≠ 0 := (Real.sinh_pos_iff.mpr (div_pos hL0 hℓ)).ne'
  have hℓ_ne : ℓ ≠ 0 := hℓ.ne'
  let F : ℝ → ℝ := fun s =>
    -(Real.sinh ((L_0 - s) / ℓ) * Real.cosh ((L_0 - s) / ℓ) / Real.sinh (L_0 / ℓ) ^ 2)
  have hF : ∀ s ∈ uIcc (0 : ℝ) L_0,
      HasDerivAt F (ℓ⁻¹ * fringeCutoff L_0 ℓ s ^ 2 +
        ℓ * (-(Real.cosh ((L_0 - s) / ℓ) / (ℓ * Real.sinh (L_0 / ℓ)))) ^ 2) s := fun s _ => by
    have hu : HasDerivAt (fun x : ℝ => (L_0 - x) / ℓ) (-ℓ⁻¹) s := by
      have h1 : HasDerivAt (fun x : ℝ => L_0 - x) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub L_0
      convert h1.div_const ℓ using 1; ring
    have hsh : HasDerivAt (fun x => Real.sinh ((L_0 - x) / ℓ))
        (Real.cosh ((L_0 - s) / ℓ) * (-ℓ⁻¹)) s :=
      (Real.hasDerivAt_sinh _).comp s hu
    have hch : HasDerivAt (fun x => Real.cosh ((L_0 - x) / ℓ))
        (Real.sinh ((L_0 - s) / ℓ) * (-ℓ⁻¹)) s :=
      (Real.hasDerivAt_cosh _).comp s hu
    have hprod := hsh.mul hch
    convert (hprod.div_const (Real.sinh (L_0 / ℓ) ^ 2)).neg using 1
    simp only [fringeCutoff]
    field_simp
    ring
  have hcont : Continuous fun s : ℝ => ℓ⁻¹ * fringeCutoff L_0 ℓ s ^ 2 +
      ℓ * (-(Real.cosh ((L_0 - s) / ℓ) / (ℓ * Real.sinh (L_0 / ℓ)))) ^ 2 := by
    unfold fringeCutoff; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _)]
  simp only [F, sub_self, zero_div, Real.sinh_zero, zero_mul, sub_zero, neg_zero, zero_sub, neg_neg]
  rw [Real.coth_eq_cosh_div_sinh]
  field_simp

/-- Exact polynomial integrals for the Hunt-jet trial profile `g(ξ) = 6ξ(1-ξ)` (Step 2.5). -/
theorem integral_hunt_polynomials (b : ℝ) (hb : b ≠ 0) :
    (∫ ξ in (0 : ℝ)..1, (6 - 12 * ξ) ^ 2 = 12) ∧
    (∫ ξ in (0 : ℝ)..1, huntG ξ ^ 2 = 6 / 5) ∧
    (∫ ξ in (0 : ℝ)..1, huntGPrim ξ ^ 2 = 13 / 35) ∧
    (∫ z in (-b)..b, (1 - z ^ 2 / b ^ 2) ^ 2 = 16 * b / 15) ∧
    (∫ z in (-b)..b, (2 * z / b ^ 2) ^ 2 = 8 / (3 * b)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · let F : ℝ → ℝ := fun ξ => 36 * ξ - 72 * ξ ^ 2 + 48 * ξ ^ 3
    have hF : ∀ ξ ∈ uIcc (0 : ℝ) 1, HasDerivAt F ((6 - 12 * ξ) ^ 2) ξ := fun ξ _ => by
      have ha : HasDerivAt (fun x : ℝ => 36 * x) (36 * 1) ξ := (hasDerivAt_id ξ).const_mul 36
      have hb1 : HasDerivAt (fun x : ℝ => 72 * x ^ 2) (72 * (2 * ξ ^ 1)) ξ := by
        simpa using (hasDerivAt_pow 2 ξ).const_mul 72
      have hc1 : HasDerivAt (fun x : ℝ => 48 * x ^ 3) (48 * (3 * ξ ^ 2)) ξ := by
        simpa using (hasDerivAt_pow 3 ξ).const_mul 48
      convert (ha.sub hb1).add hc1 using 1; ring
    have hcont : Continuous fun ξ : ℝ => (6 - 12 * ξ) ^ 2 := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _)]
    simp [F]; norm_num
  · let F : ℝ → ℝ := fun ξ => 12 * ξ ^ 3 - 18 * ξ ^ 4 + (36 / 5 : ℝ) * ξ ^ 5
    have hF : ∀ ξ ∈ uIcc (0 : ℝ) 1, HasDerivAt F (huntG ξ ^ 2) ξ := fun ξ _ => by
      have h1 := ((hasDerivAt_pow 3 ξ).const_mul 12).sub ((hasDerivAt_pow 4 ξ).const_mul 18)
      have h2 := h1.add ((hasDerivAt_pow 5 ξ).const_mul (36 / 5 : ℝ))
      convert h2 using 1; simp [huntG]; ring
    have hcont : Continuous fun ξ : ℝ => huntG ξ ^ 2 := by unfold huntG; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _)]
    simp [F]; norm_num
  · let F : ℝ → ℝ := fun ξ => (9 / 5 : ℝ) * ξ ^ 5 - 2 * ξ ^ 6 + (4 / 7 : ℝ) * ξ ^ 7
    have hF : ∀ ξ ∈ uIcc (0 : ℝ) 1, HasDerivAt F (huntGPrim ξ ^ 2) ξ := fun ξ _ => by
      have h1 := ((hasDerivAt_pow 5 ξ).const_mul (9 / 5 : ℝ)).sub ((hasDerivAt_pow 6 ξ).const_mul 2)
      have h2 := h1.add ((hasDerivAt_pow 7 ξ).const_mul (4 / 7 : ℝ))
      convert h2 using 1; simp [huntGPrim]; ring
    have hcont : Continuous fun ξ : ℝ => huntGPrim ξ ^ 2 := by unfold huntGPrim; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _)]
    simp [F]; norm_num
  · let F : ℝ → ℝ := fun z => z - (2 / (3 * b ^ 2)) * z ^ 3 + (1 / (5 * b ^ 4)) * z ^ 5
    have hF : ∀ z ∈ uIcc (-b) b, HasDerivAt F ((1 - z ^ 2 / b ^ 2) ^ 2) z := fun z _ => by
      have ha : HasDerivAt (fun x : ℝ => x) 1 z := hasDerivAt_id z
      have hb1 : HasDerivAt (fun x : ℝ => (2 / (3 * b ^ 2)) * x ^ 3)
          ((2 / (3 * b ^ 2)) * (3 * z ^ 2)) z := by
        simpa using (hasDerivAt_pow 3 z).const_mul (2 / (3 * b ^ 2))
      have hc1 : HasDerivAt (fun x : ℝ => (1 / (5 * b ^ 4)) * x ^ 5)
          ((1 / (5 * b ^ 4)) * (5 * z ^ 4)) z := by
        convert (hasDerivAt_pow 5 z).const_mul (1 / (5 * b ^ 4)) using 1
      convert (ha.sub hb1).add hc1 using 1; field_simp; ring
    have hcont : Continuous fun z : ℝ => (1 - z ^ 2 / b ^ 2) ^ 2 := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _)]
    simp only [F]; field_simp; ring
  · let F : ℝ → ℝ := fun z => (4 / (3 * b ^ 4)) * z ^ 3
    have hF : ∀ z ∈ uIcc (-b) b, HasDerivAt F ((2 * z / b ^ 2) ^ 2) z := fun z _ => by
      convert (hasDerivAt_pow 3 z).const_mul (4 / (3 * b ^ 4)) using 1; field_simp; ring
    have hcont : Continuous fun z : ℝ => (2 * z / b ^ 2) ^ 2 := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _)]
    simp only [F]; field_simp; ring

/-- Exact trigonometric integrals for `φ_δ(z) = sin²(π z / δ)` on `[0, δ]` (Step 1.4). -/
theorem integral_phiDelta_norms {δ : ℝ} (hδ : 0 < δ) :
    (∫ z in (0 : ℝ)..δ, (Real.sin (Real.pi * z / δ)) ^ 4 = (3 / 8 : ℝ) * δ) ∧
    (∫ z in (0 : ℝ)..δ, ((Real.pi / δ) * Real.sin (2 * Real.pi * z / δ)) ^ 2 = Real.pi ^ 2 / (2 * δ)) ∧
    (∫ z in (0 : ℝ)..δ, ((2 * Real.pi ^ 2 / δ ^ 2) * Real.cos (2 * Real.pi * z / δ)) ^ 2 =
      2 * Real.pi ^ 4 / δ ^ 3) := by
  have hδne : δ ≠ 0 := hδ.ne'
  have hpine : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlinMul : ∀ (c z : ℝ), HasDerivAt (fun x : ℝ => c * x / δ) (c / δ) z := fun c z => by
    have h1 : HasDerivAt (fun x : ℝ => c * x) (c * 1) z := (hasDerivAt_id z).const_mul c
    convert h1.div_const δ using 1; ring
  refine ⟨?_, ?_, ?_⟩
  · let F : ℝ → ℝ := fun z =>
      (3 / 8 : ℝ) * z - (δ / (4 * Real.pi)) * Real.sin (2 * Real.pi * z / δ) +
        (δ / (32 * Real.pi)) * Real.sin (4 * Real.pi * z / δ)
    have hF : ∀ z ∈ uIcc (0 : ℝ) δ, HasDerivAt F ((Real.sin (Real.pi * z / δ)) ^ 4) z := fun z _ => by
      have ha : HasDerivAt (fun x : ℝ => (3 / 8 : ℝ) * x) (3 / 8 : ℝ) z := by
        simpa using (hasDerivAt_id z).const_mul (3 / 8 : ℝ)
      have hb : HasDerivAt (fun x : ℝ => (δ / (4 * Real.pi)) * Real.sin (2 * Real.pi * x / δ))
          ((δ / (4 * Real.pi)) * (Real.cos (2 * Real.pi * z / δ) * (2 * Real.pi / δ))) z :=
        ((Real.hasDerivAt_sin _).comp z (hlinMul (2 * Real.pi) z)).const_mul _
      have hc : HasDerivAt (fun x : ℝ => (δ / (32 * Real.pi)) * Real.sin (4 * Real.pi * x / δ))
          ((δ / (32 * Real.pi)) * (Real.cos (4 * Real.pi * z / δ) * (4 * Real.pi / δ))) z :=
        ((Real.hasDerivAt_sin _).comp z (hlinMul (4 * Real.pi) z)).const_mul _
      convert (ha.sub hb).add hc using 1
      set θ := Real.pi * z / δ
      have h2 : 2 * Real.pi * z / δ = 2 * θ := by dsimp [θ]; ring
      have h4 : 4 * Real.pi * z / δ = 2 * (2 * θ) := by dsimp [θ]; ring
      rw [h2, h4, Real.cos_two_mul (2 * θ), Real.cos_two_mul θ]
      have hpy : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := Real.cos_sq' θ
      have htrig : (3 / 8 : ℝ) - (1 / 2 : ℝ) * (2 * Real.cos θ ^ 2 - 1) +
          (1 / 8 : ℝ) * (2 * (2 * Real.cos θ ^ 2 - 1) ^ 2 - 1) = Real.sin θ ^ 4 := by
        rw [hpy]; ring
      have hsimp : (3 / 8 : ℝ) - (δ / (4 * Real.pi)) * ((2 * Real.cos θ ^ 2 - 1) * (2 * Real.pi / δ)) +
          (δ / (32 * Real.pi)) * ((2 * (2 * Real.cos θ ^ 2 - 1) ^ 2 - 1) * (4 * Real.pi / δ)) =
          (3 / 8 : ℝ) - (1 / 2 : ℝ) * (2 * Real.cos θ ^ 2 - 1) +
          (1 / 8 : ℝ) * (2 * (2 * Real.cos θ ^ 2 - 1) ^ 2 - 1) := by
        field_simp; ring
      rw [hsimp, htrig]
    have hcont : Continuous fun z : ℝ => (Real.sin (Real.pi * z / δ)) ^ 4 := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _)]
    simp only [F, mul_zero, zero_div, Real.sin_zero, sub_zero, add_zero]
    have h2 : 2 * Real.pi * δ / δ = 2 * Real.pi := by field_simp
    have h4 : 4 * Real.pi * δ / δ = 2 * (2 * Real.pi) := by field_simp; ring
    rw [h2, h4, Real.sin_two_pi, Real.sin_two_mul, Real.sin_two_pi]
    ring
  · let F : ℝ → ℝ := fun z =>
      (Real.pi ^ 2 / δ ^ 2) * ((1 / 2 : ℝ) * z - (δ / (8 * Real.pi)) * Real.sin (4 * Real.pi * z / δ))
    have hF : ∀ z ∈ uIcc (0 : ℝ) δ,
        HasDerivAt F (((Real.pi / δ) * Real.sin (2 * Real.pi * z / δ)) ^ 2) z := fun z _ => by
      have ha : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x) (1 / 2 : ℝ) z := by
        simpa using (hasDerivAt_id z).const_mul (1 / 2 : ℝ)
      have hb : HasDerivAt (fun x : ℝ => (δ / (8 * Real.pi)) * Real.sin (4 * Real.pi * x / δ))
          ((δ / (8 * Real.pi)) * (Real.cos (4 * Real.pi * z / δ) * (4 * Real.pi / δ))) z :=
        ((Real.hasDerivAt_sin _).comp z (hlinMul (4 * Real.pi) z)).const_mul _
      convert (ha.sub hb).const_mul (Real.pi ^ 2 / δ ^ 2) using 1
      set φ := 2 * Real.pi * z / δ
      have h4 : 4 * Real.pi * z / δ = 2 * φ := by dsimp [φ]; ring
      rw [h4, Real.cos_two_mul']
      have hpy : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
      field_simp; nlinarith [hpy]
    have hcont : Continuous fun z : ℝ => ((Real.pi / δ) * Real.sin (2 * Real.pi * z / δ)) ^ 2 := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _)]
    simp only [F, mul_zero, zero_div, Real.sin_zero, sub_zero]
    have h4 : 4 * Real.pi * δ / δ = 2 * (2 * Real.pi) := by field_simp; ring
    rw [h4, Real.sin_two_mul, Real.sin_two_pi]
    field_simp; ring
  · let F : ℝ → ℝ := fun z =>
      (4 * Real.pi ^ 4 / δ ^ 4) * ((1 / 2 : ℝ) * z + (δ / (8 * Real.pi)) * Real.sin (4 * Real.pi * z / δ))
    have hF : ∀ z ∈ uIcc (0 : ℝ) δ,
        HasDerivAt F (((2 * Real.pi ^ 2 / δ ^ 2) * Real.cos (2 * Real.pi * z / δ)) ^ 2) z := fun z _ => by
      have ha : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x) (1 / 2 : ℝ) z := by
        simpa using (hasDerivAt_id z).const_mul (1 / 2 : ℝ)
      have hb : HasDerivAt (fun x : ℝ => (δ / (8 * Real.pi)) * Real.sin (4 * Real.pi * x / δ))
          ((δ / (8 * Real.pi)) * (Real.cos (4 * Real.pi * z / δ) * (4 * Real.pi / δ))) z :=
        ((Real.hasDerivAt_sin _).comp z (hlinMul (4 * Real.pi) z)).const_mul _
      convert (ha.add hb).const_mul (4 * Real.pi ^ 4 / δ ^ 4) using 1
      set φ := 2 * Real.pi * z / δ
      have h4 : 4 * Real.pi * z / δ = 2 * φ := by dsimp [φ]; ring
      rw [h4, Real.cos_two_mul]
      field_simp; ring
    have hcont : Continuous fun z : ℝ => ((2 * Real.pi ^ 2 / δ ^ 2) * Real.cos (2 * Real.pi * z / δ)) ^ 2 := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _)]
    simp only [F, mul_zero, zero_div, Real.sin_zero, add_zero]
    have h4 : 4 * Real.pi * δ / δ = 2 * (2 * Real.pi) := by field_simp; ring
    rw [h4, Real.sin_two_mul, Real.sin_two_pi]
    field_simp; ring

/-! ## 5. Certified Alternating-Series Root Bracket for `J₀` (`j₀₁ ∈ (2.404825, 2.404826)`) -/

/-- Unsigned term `(x/2)^{2k} / (k!)²` of the Bessel series `besselJ0 x`. -/
def besselTerm (x : ℝ) (k : ℕ) : ℝ :=
  (x / 2) ^ (2 * k) / ((Nat.factorial k : ℝ) ^ 2)

lemma besselTerm_antitone {x : ℝ} (hx0 : 0 ≤ x) (hx3 : x ≤ 3) :
    ∀ k : ℕ, 1 ≤ k → besselTerm x (k + 1) ≤ besselTerm x k := by
  intro k hk
  simp only [besselTerm]
  have hfac : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℝ)) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [hfac, mul_pow, show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
  have hk2 : (2 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hk
  have hsq : (x / 2) ^ 2 ≤ ((k + 1 : ℝ)) ^ 2 := by nlinarith
  have hfac_pos : 0 < (Nat.factorial k : ℝ) ^ 2 := by positivity
  have hk_pos : 0 < ((k + 1 : ℝ)) ^ 2 := by positivity
  have hnum_nn : 0 ≤ (x / 2) ^ (2 * k) := by positivity
  rw [div_le_div_iff₀ (mul_pos hk_pos hfac_pos) hfac_pos]
  nlinarith [mul_le_mul_of_nonneg_left hsq hnum_nn]

lemma besselTerm_summable (x : ℝ) : Summable (besselTerm x) := by
  have hdom : Summable (fun k : ℕ => ((x / 2) ^ 2) ^ k / (Nat.factorial k : ℝ)) := by
    simpa [div_eq_mul_inv, mul_comm] using Real.summable_pow_div_factorial ((x / 2) ^ 2)
  refine Summable.of_nonneg_of_le (fun k => by
    simp only [besselTerm]
    have h2k : 0 ≤ (x / 2) ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
    exact div_nonneg h2k (sq_nonneg _)) (fun k => ?_) hdom
  simp only [besselTerm]
  rw [pow_mul]
  have hfac1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hfac_pos : 0 < (Nat.factorial k : ℝ) := by linarith
  have hfac_sq : (Nat.factorial k : ℝ) ≤ (Nat.factorial k : ℝ) ^ 2 := by nlinarith
  have hnum_nn : 0 ≤ ((x / 2) ^ 2) ^ k := pow_nonneg (sq_nonneg _) k
  exact div_le_div_of_nonneg_left hnum_nn hfac_pos hfac_sq

/-- Helper: if consecutive pairs `f (2j) + f (2j+1) ≥ 0` for all `j`, then `0 ≤ ∑' k, f k`. -/
lemma tsum_nonneg_of_pair_nonneg {f : ℕ → ℝ} (hf : Summable f)
    (hpair : ∀ j : ℕ, 0 ≤ f (2 * j) + f (2 * j + 1)) :
    0 ≤ ∑' k : ℕ, f k := by
  have hlim : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (2 * N), f k) atTop (𝓝 (∑' k : ℕ, f k)) :=
    hf.hasSum.tendsto_sum_nat.comp (tendsto_atTop_atTop_of_monotone (fun a b h => by omega)
      (fun b => ⟨b, by omega⟩))
  refine ge_of_tendsto hlim (Eventually.of_forall fun N => ?_)
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [hpair n]

/-- Helper: if consecutive pairs `f (2j) + f (2j+1) ≤ 0` for all `j`, then `∑' k, f k ≤ 0`. -/
lemma tsum_nonpos_of_pair_nonpos {f : ℕ → ℝ} (hf : Summable f)
    (hpair : ∀ j : ℕ, f (2 * j) + f (2 * j + 1) ≤ 0) :
    (∑' k : ℕ, f k) ≤ 0 := by
  have h := tsum_nonneg_of_pair_nonneg hf.neg (fun j => by
    change 0 ≤ -f (2 * j) + -f (2 * j + 1); linarith [hpair j])
  have hneg : (∑' k : ℕ, -f k) = -(∑' k : ℕ, f k) := tsum_neg
  linarith

/-- Alternating-series lower and upper bounds on `besselJ0 x` for `x ∈ [0, 3]` at order `2m`. -/
lemma besselJ0_bounds_even {x : ℝ} (hx0 : 0 ≤ x) (hx3 : x ≤ 3) (m : ℕ) (hm : 1 ≤ m) :
    (∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * besselTerm x k) ≤ besselJ0 x ∧
    besselJ0 x ≤ (∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k * besselTerm x k) := by
  have hsum : Summable (fun k : ℕ => (-1 : ℝ) ^ k * besselTerm x k) :=
    (besselTerm_summable x).of_norm_bounded (g := besselTerm x) (fun k => by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg]
      simp only [besselTerm]; positivity)
  have hJ : besselJ0 x = ∑' k : ℕ, (-1 : ℝ) ^ k * besselTerm x k := by
    simp only [besselJ0, besselTerm, mul_div_assoc]
  rw [hJ]
  constructor
  · rw [← hsum.sum_add_tsum_nat_add (2 * m)]
    have hsh : Summable (fun k : ℕ => (-1 : ℝ) ^ (k + 2 * m) * besselTerm x (k + 2 * m)) :=
      hsum.comp_injective (add_left_injective (2 * m))
    have htail_nn : 0 ≤ ∑' k : ℕ, (-1 : ℝ) ^ (k + 2 * m) * besselTerm x (k + 2 * m) := by
      apply tsum_nonneg_of_pair_nonneg hsh
      intro j
      have h1 : (-1 : ℝ) ^ (2 * j + 2 * m) = 1 := by
        rw [show 2 * j + 2 * m = 2 * (j + m) by ring, pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (2 * j + 1 + 2 * m) = -1 := by
        rw [show 2 * j + 1 + 2 * m = (2 * j + 2 * m) + 1 by ring, pow_succ, h1]; norm_num
      rw [h1, h2, one_mul, neg_one_mul]
      have hidx : 2 * j + 1 + 2 * m = (2 * j + 2 * m) + 1 := by ring
      rw [hidx]
      linarith [besselTerm_antitone hx0 hx3 (2 * j + 2 * m) (by omega)]
    linarith
  · rw [← hsum.sum_add_tsum_nat_add (2 * m + 1)]
    have hsh : Summable (fun k : ℕ => (-1 : ℝ) ^ (k + (2 * m + 1)) * besselTerm x (k + (2 * m + 1))) :=
      hsum.comp_injective (add_left_injective (2 * m + 1))
    have htail_np : (∑' k : ℕ, (-1 : ℝ) ^ (k + (2 * m + 1)) * besselTerm x (k + (2 * m + 1))) ≤ 0 := by
      apply tsum_nonpos_of_pair_nonpos hsh
      intro j
      have h1 : (-1 : ℝ) ^ (2 * j + (2 * m + 1)) = -1 := by
        rw [show 2 * j + (2 * m + 1) = 2 * (j + m) + 1 by ring, pow_succ, pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (2 * j + 1 + (2 * m + 1)) = 1 := by
        rw [show 2 * j + 1 + (2 * m + 1) = (2 * j + (2 * m + 1)) + 1 by ring, pow_succ, h1]; norm_num
      rw [h1, h2, neg_one_mul, one_mul]
      have hidx : 2 * j + 1 + (2 * m + 1) = (2 * j + (2 * m + 1)) + 1 := by ring
      rw [hidx]
      linarith [besselTerm_antitone hx0 hx3 (2 * j + (2 * m + 1)) (by omega)]
    linarith

/-- **Positivity of `J₀` on `[0, 2.404825]`**: excludes positive zeros of `J₀` on `[0, 2.404825]`. -/
theorem besselJ0_pos_on_Icc : ∀ x ∈ Icc (0 : ℝ) 2.404825, 0 < besselJ0 x := by
  -- Define the degree-11 polynomial in `u = x²` matching the 12-term alternating lower bound.
  let P : ℝ → ℝ := fun u =>
    ∑ k ∈ Finset.range 12, (-1 : ℝ) ^ k * u ^ k / ((4 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2)
  have hP_eq : ∀ x : ℝ, P (x ^ 2) = ∑ k ∈ Finset.range 12, (-1 : ℝ) ^ k * besselTerm x k := by
    intro x
    apply Finset.sum_congr rfl
    intro k _
    simp only [besselTerm]
    rw [div_pow, pow_mul, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    ring
  have hP_deriv : ∀ u : ℝ, HasDerivAt P
      (∑ k ∈ Finset.range 12,
        (-1 : ℝ) ^ k * ((k : ℝ) * u ^ (k - 1)) / ((4 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2)) u := by
    intro u
    have hterm : ∀ k ∈ Finset.range 12, HasDerivAt
        (fun t : ℝ => (-1 : ℝ) ^ k * t ^ k / ((4 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2))
        ((-1 : ℝ) ^ k * ((k : ℝ) * u ^ (k - 1)) / ((4 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2)) u := by
      intro k _
      simpa [mul_div_assoc] using
        ((hasDerivAt_pow k u).const_mul ((-1 : ℝ) ^ k)).div_const
          ((4 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2)
    simpa [P] using HasDerivAt.fun_sum hterm
  have hP_deriv_nonpos : ∀ u ∈ Icc (0 : ℝ) 6,
      (∑ k ∈ Finset.range 12,
        (-1 : ℝ) ^ k * ((k : ℝ) * u ^ (k - 1)) / ((4 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2)) ≤ 0 := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have hu6 : u ≤ 6 := hu.2
    -- Pair each odd-index negative term `k = 2j+1` with its following positive term `k = 2j+2`.
    have hsplit : (∑ k ∈ Finset.range 12,
        (-1 : ℝ) ^ k * ((k : ℝ) * u ^ (k - 1)) / ((4 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2)) =
        ((-1 / 4) * (1 - u / 8)) +
        ((-3 * u ^ 2 / 2304) * (1 - u / 48)) +
        ((-5 * u ^ 4 / (4 ^ 5 * (Nat.factorial 5 : ℝ) ^ 2)) * (1 - u / 120)) +
        ((-7 * u ^ 6 / (4 ^ 7 * (Nat.factorial 7 : ℝ) ^ 2)) * (1 - u / 224)) +
        ((-9 * u ^ 8 / (4 ^ 9 * (Nat.factorial 9 : ℝ) ^ 2)) * (1 - u / 360)) +
        (-11 * u ^ 10 / (4 ^ 11 * (Nat.factorial 11 : ℝ) ^ 2)) := by
      simp [Finset.sum_range_succ, Nat.factorial]
      ring
    rw [hsplit]
    have h1 : (-1 / 4 : ℝ) * (1 - u / 8) ≤ 0 := by nlinarith
    have h2 : (-3 * u ^ 2 / 2304 : ℝ) * (1 - u / 48) ≤ 0 := by
      have : 0 ≤ u ^ 2 := sq_nonneg u
      have : 0 ≤ 1 - u / 48 := by linarith
      nlinarith
    have h3 : (-5 * u ^ 4 / (4 ^ 5 * (Nat.factorial 5 : ℝ) ^ 2)) * (1 - u / 120) ≤ 0 := by
      have : 0 ≤ 5 * u ^ 4 / (4 ^ 5 * (Nat.factorial 5 : ℝ) ^ 2) := by positivity
      have : 0 ≤ 1 - u / 120 := by linarith
      nlinarith
    have h4 : (-7 * u ^ 6 / (4 ^ 7 * (Nat.factorial 7 : ℝ) ^ 2)) * (1 - u / 224) ≤ 0 := by
      have : 0 ≤ 7 * u ^ 6 / (4 ^ 7 * (Nat.factorial 7 : ℝ) ^ 2) := by positivity
      have : 0 ≤ 1 - u / 224 := by linarith
      nlinarith
    have h5 : (-9 * u ^ 8 / (4 ^ 9 * (Nat.factorial 9 : ℝ) ^ 2)) * (1 - u / 360) ≤ 0 := by
      have : 0 ≤ 9 * u ^ 8 / (4 ^ 9 * (Nat.factorial 9 : ℝ) ^ 2) := by positivity
      have : 0 ≤ 1 - u / 360 := by linarith
      nlinarith
    have h6 : (-11 * u ^ 10 / (4 ^ 11 * (Nat.factorial 11 : ℝ) ^ 2)) ≤ 0 := by
      have : 0 ≤ 11 * u ^ 10 / (4 ^ 11 * (Nat.factorial 11 : ℝ) ^ 2) := by positivity
      linarith
    linarith
  have hP_anti : AntitoneOn P (Icc (0 : ℝ) 6) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 6)
      (fun u _ => (hP_deriv u).continuousAt.continuousWithinAt)
      (fun u _ => (hP_deriv u).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hP_deriv u).deriv]; exact hP_deriv_nonpos u (interior_subset hu))
  have hP_end : 0 < P ((2.404825 : ℝ) ^ 2) := by
    rw [hP_eq]
    simp [Finset.sum_range_succ, besselTerm, Nat.factorial]
    norm_num
  intro x hx
  have hx0 : 0 ≤ x := hx.1
  have hxhi : x ≤ 2.404825 := hx.2
  have hlb := (besselJ0_bounds_even hx0 (by linarith) 6 (by omega)).1
  rw [← hP_eq x] at hlb
  have hle : P ((2.404825 : ℝ) ^ 2) ≤ P (x ^ 2) :=
    hP_anti ⟨by positivity, by nlinarith⟩ ⟨by norm_num, by norm_num⟩ (by nlinarith)
  linarith

/-- **Certified numerical zero bracket for `J₀`**:
`0 < J₀(x)` for all `x ∈ [0, 2.404825]` and `J₀(2.404826) < 0`, certifying a zero
`j₀₁ ∈ (2.404825, 2.404826)` and excluding positive zeros on `[0, 2.404825]`, with
`1.445795 < j₀₁² / 4 < 1.445798` (this lemma stands separately from `HartmannChannelFlow`). -/
theorem besselJ0_first_zero_bracket :
    (∀ x ∈ Icc (0 : ℝ) 2.404825, 0 < besselJ0 x) ∧ besselJ0 (2.404826 : ℝ) < 0 ∧
    ∃ j01 ∈ Ioo (2.404825 : ℝ) 2.404826,
      besselJ0 j01 = 0 ∧ (1.445795 : ℝ) < j01 ^ 2 / 4 ∧ j01 ^ 2 / 4 < 1.445798 := by
  have hpos_all : ∀ x ∈ Icc (0 : ℝ) 2.404825, 0 < besselJ0 x := besselJ0_pos_on_Icc
  have hlo : 0 < besselJ0 (2.404825 : ℝ) := hpos_all 2.404825 ⟨by norm_num, le_rfl⟩
  have hhi : besselJ0 (2.404826 : ℝ) < 0 := by
    have h1 := (besselJ0_bounds_even (x := 2.404826) (by norm_num) (by norm_num) 6 (by omega)).2
    have h2 : (∑ k ∈ Finset.range 13, (-1 : ℝ) ^ k * besselTerm 2.404826 k) < 0 := by
      simp [Finset.sum_range_succ, besselTerm, Nat.factorial]
      norm_num
    linarith
  have hcont : ContinuousOn besselJ0 (Icc (2.404825 : ℝ) 2.404826) := by
    have hcont_all : ContinuousOn besselJ0 (Icc (0 : ℝ) 3) := by
      have hUnif : TendstoUniformlyOn
          (fun N x => ∑ k ∈ Finset.range N, ((-1 : ℝ) ^ k * (x / 2) ^ (2 * k)) / ((Nat.factorial k : ℝ) ^ 2))
          besselJ0 atTop (Icc (0 : ℝ) 3) := by
        apply tendstoUniformlyOn_tsum_nat (u := fun k => besselTerm 3 k) (besselTerm_summable 3)
        intro k x hx
        have hpos1 : 0 ≤ (x / 2) ^ (2 * k) := pow_nonneg (by linarith [hx.1]) _
        have hpos2 : 0 ≤ (Nat.factorial k : ℝ) ^ 2 := sq_nonneg _
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg hpos1, abs_of_nonneg hpos2]
        simp only [besselTerm]
        gcongr
        · linarith [hx.1]
        · exact hx.2
      exact hUnif.continuousOn (Frequently.of_forall fun N =>
        (by fun_prop : Continuous fun x : ℝ =>
          ∑ k ∈ Finset.range N, ((-1 : ℝ) ^ k * (x / 2) ^ (2 * k)) / ((Nat.factorial k : ℝ) ^ 2)).continuousOn)
    exact hcont_all.mono (Icc_subset_Icc (by norm_num) (by norm_num))
  have hmem : (0 : ℝ) ∈ Icc (besselJ0 2.404826) (besselJ0 2.404825) := ⟨hhi.le, hlo.le⟩
  obtain ⟨j01, hj_mem, hj0⟩ := intermediate_value_Icc' (by norm_num : (2.404825 : ℝ) ≤ 2.404826) hcont hmem
  have hj_open : j01 ∈ Ioo (2.404825 : ℝ) 2.404826 := by
    refine ⟨lt_of_le_of_ne hj_mem.1 ?_, lt_of_le_of_ne hj_mem.2 ?_⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  refine ⟨hpos_all, hhi, j01, hj_open, hj0, ?_, ?_⟩
  · nlinarith [hj_open.1, hj_open.2]
  · nlinarith [hj_open.1, hj_open.2]

/-- Tighter positivity of `J₀` on `[0, 2.40482555]`, tightening the bracket on `j₀₁` to
`(2.40482555, 2.40482556)` and `Λ₁ = j₀₁² / 4 ∈ (1.44579648, 1.44579650)`. -/
theorem besselJ0_pos_on_Icc_tight : ∀ x ∈ Icc (0 : ℝ) 2.40482555, 0 < besselJ0 x := by
  let P : ℝ → ℝ := fun u =>
    ∑ k ∈ Finset.range 12, (-1 : ℝ) ^ k * u ^ k / ((4 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2)
  have hP_eq : ∀ x : ℝ, P (x ^ 2) = ∑ k ∈ Finset.range 12, (-1 : ℝ) ^ k * besselTerm x k := by
    intro x
    apply Finset.sum_congr rfl
    intro k _
    simp only [besselTerm]
    rw [div_pow, pow_mul, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    ring
  have hP_deriv : ∀ u : ℝ, HasDerivAt P
      (∑ k ∈ Finset.range 12,
        (-1 : ℝ) ^ k * ((k : ℝ) * u ^ (k - 1)) / ((4 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2)) u := by
    intro u
    have hterm : ∀ k ∈ Finset.range 12, HasDerivAt
        (fun t : ℝ => (-1 : ℝ) ^ k * t ^ k / ((4 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2))
        ((-1 : ℝ) ^ k * ((k : ℝ) * u ^ (k - 1)) / ((4 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2)) u := by
      intro k _
      simpa [mul_div_assoc] using
        ((hasDerivAt_pow k u).const_mul ((-1 : ℝ) ^ k)).div_const
          ((4 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2)
    simpa [P] using HasDerivAt.fun_sum hterm
  have hP_deriv_nonpos : ∀ u ∈ Icc (0 : ℝ) 6,
      (∑ k ∈ Finset.range 12,
        (-1 : ℝ) ^ k * ((k : ℝ) * u ^ (k - 1)) / ((4 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2)) ≤ 0 := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have hu6 : u ≤ 6 := hu.2
    have hsplit : (∑ k ∈ Finset.range 12,
        (-1 : ℝ) ^ k * ((k : ℝ) * u ^ (k - 1)) / ((4 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2)) =
        ((-1 / 4) * (1 - u / 8)) +
        ((-3 * u ^ 2 / 2304) * (1 - u / 48)) +
        ((-5 * u ^ 4 / (4 ^ 5 * (Nat.factorial 5 : ℝ) ^ 2)) * (1 - u / 120)) +
        ((-7 * u ^ 6 / (4 ^ 7 * (Nat.factorial 7 : ℝ) ^ 2)) * (1 - u / 224)) +
        ((-9 * u ^ 8 / (4 ^ 9 * (Nat.factorial 9 : ℝ) ^ 2)) * (1 - u / 360)) +
        (-11 * u ^ 10 / (4 ^ 11 * (Nat.factorial 11 : ℝ) ^ 2)) := by
      simp [Finset.sum_range_succ, Nat.factorial]
      ring
    rw [hsplit]
    have h1 : (-1 / 4 : ℝ) * (1 - u / 8) ≤ 0 := by nlinarith
    have h2 : (-3 * u ^ 2 / 2304 : ℝ) * (1 - u / 48) ≤ 0 := by
      have : 0 ≤ u ^ 2 := sq_nonneg u
      have : 0 ≤ 1 - u / 48 := by linarith
      nlinarith
    have h3 : (-5 * u ^ 4 / (4 ^ 5 * (Nat.factorial 5 : ℝ) ^ 2)) * (1 - u / 120) ≤ 0 := by
      have : 0 ≤ 5 * u ^ 4 / (4 ^ 5 * (Nat.factorial 5 : ℝ) ^ 2) := by positivity
      have : 0 ≤ 1 - u / 120 := by linarith
      nlinarith
    have h4 : (-7 * u ^ 6 / (4 ^ 7 * (Nat.factorial 7 : ℝ) ^ 2)) * (1 - u / 224) ≤ 0 := by
      have : 0 ≤ 7 * u ^ 6 / (4 ^ 7 * (Nat.factorial 7 : ℝ) ^ 2) := by positivity
      have : 0 ≤ 1 - u / 224 := by linarith
      nlinarith
    have h5 : (-9 * u ^ 8 / (4 ^ 9 * (Nat.factorial 9 : ℝ) ^ 2)) * (1 - u / 360) ≤ 0 := by
      have : 0 ≤ 9 * u ^ 8 / (4 ^ 9 * (Nat.factorial 9 : ℝ) ^ 2) := by positivity
      have : 0 ≤ 1 - u / 360 := by linarith
      nlinarith
    have h6 : (-11 * u ^ 10 / (4 ^ 11 * (Nat.factorial 11 : ℝ) ^ 2)) ≤ 0 := by
      have : 0 ≤ 11 * u ^ 10 / (4 ^ 11 * (Nat.factorial 11 : ℝ) ^ 2) := by positivity
      linarith
    linarith
  have hP_anti : AntitoneOn P (Icc (0 : ℝ) 6) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 6)
      (fun u _ => (hP_deriv u).continuousAt.continuousWithinAt)
      (fun u _ => (hP_deriv u).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hP_deriv u).deriv]; exact hP_deriv_nonpos u (interior_subset hu))
  have hP_end : 0 < P ((2.40482555 : ℝ) ^ 2) := by
    rw [hP_eq]
    simp [Finset.sum_range_succ, besselTerm, Nat.factorial]
    norm_num
  intro x hx
  have hx0 : 0 ≤ x := hx.1
  have hxhi : x ≤ 2.40482555 := hx.2
  have hlb := (besselJ0_bounds_even hx0 (by linarith) 6 (by omega)).1
  rw [← hP_eq x] at hlb
  have hle : P ((2.40482555 : ℝ) ^ 2) ≤ P (x ^ 2) :=
    hP_anti ⟨by positivity, by nlinarith⟩ ⟨by norm_num, by norm_num⟩ (by nlinarith)
  linarith

/-- **Tight certified zero bracket for `J₀`:**
`0 < J₀(x)` on `[0, 2.40482555]` and `J₀(2.40482556) < 0`, certifying a zero
`j01 ∈ (2.40482555, 2.40482556)` with `1.44579648 < j01² / 4 < 1.44579650`. -/
theorem besselJ0_first_zero_bracket_tight :
    (∀ x ∈ Icc (0 : ℝ) 2.40482555, 0 < besselJ0 x) ∧ besselJ0 (2.40482556 : ℝ) < 0 ∧
    ∃ j01 ∈ Ioo (2.40482555 : ℝ) 2.40482556,
      besselJ0 j01 = 0 ∧ (1.44579648 : ℝ) < j01 ^ 2 / 4 ∧ j01 ^ 2 / 4 < 1.44579650 := by
  have hpos_all : ∀ x ∈ Icc (0 : ℝ) 2.40482555, 0 < besselJ0 x := besselJ0_pos_on_Icc_tight
  have hlo : 0 < besselJ0 (2.40482555 : ℝ) := hpos_all 2.40482555 ⟨by norm_num, le_rfl⟩
  have hhi : besselJ0 (2.40482556 : ℝ) < 0 := by
    have h1 := (besselJ0_bounds_even (x := 2.40482556) (by norm_num) (by norm_num) 6 (by omega)).2
    have h2 : (∑ k ∈ Finset.range 13, (-1 : ℝ) ^ k * besselTerm 2.40482556 k) < 0 := by
      simp [Finset.sum_range_succ, besselTerm, Nat.factorial]
      norm_num
    linarith
  have hcont : ContinuousOn besselJ0 (Icc (2.40482555 : ℝ) 2.40482556) := by
    have hcont_all : ContinuousOn besselJ0 (Icc (0 : ℝ) 3) := by
      have hUnif : TendstoUniformlyOn
          (fun N x => ∑ k ∈ Finset.range N, ((-1 : ℝ) ^ k * (x / 2) ^ (2 * k)) / ((Nat.factorial k : ℝ) ^ 2))
          besselJ0 atTop (Icc (0 : ℝ) 3) := by
        apply tendstoUniformlyOn_tsum_nat (u := fun k => besselTerm 3 k) (besselTerm_summable 3)
        intro k x hx
        have hpos1 : 0 ≤ (x / 2) ^ (2 * k) := pow_nonneg (by linarith [hx.1]) _
        have hpos2 : 0 ≤ (Nat.factorial k : ℝ) ^ 2 := sq_nonneg _
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg hpos1, abs_of_nonneg hpos2]
        simp only [besselTerm]
        gcongr
        · linarith [hx.1]
        · exact hx.2
      exact hUnif.continuousOn (Frequently.of_forall fun N =>
        (by fun_prop : Continuous fun x : ℝ =>
          ∑ k ∈ Finset.range N, ((-1 : ℝ) ^ k * (x / 2) ^ (2 * k)) / ((Nat.factorial k : ℝ) ^ 2)).continuousOn)
    exact hcont_all.mono (Icc_subset_Icc (by norm_num) (by norm_num))
  have hmem : (0 : ℝ) ∈ Icc (besselJ0 2.40482556) (besselJ0 2.40482555) := ⟨hhi.le, hlo.le⟩
  obtain ⟨j01, hj_mem, hj0⟩ := intermediate_value_Icc' (by norm_num : (2.40482555 : ℝ) ≤ 2.40482556) hcont hmem
  have hj_open : j01 ∈ Ioo (2.40482555 : ℝ) 2.40482556 := by
    refine ⟨lt_of_le_of_ne hj_mem.1 ?_, lt_of_le_of_ne hj_mem.2 ?_⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  refine ⟨hpos_all, hhi, j01, hj_open, hj0, ?_, ?_⟩
  · nlinarith [hj_open.1, hj_open.2]
  · nlinarith [hj_open.1, hj_open.2]

/-- Any first positive zero `j01` of `besselJ0` automatically lies in `(2.40482555, 2.40482556)`
and satisfies `1.44579648 < j01² / 4 < 1.44579650`. -/
theorem besselJ0_first_zero_bounds {j01 : ℝ}
    (hj_pos : 0 < j01) (hj_zero : besselJ0 j01 = 0)
    (hj_min : ∀ x ∈ Ioo (0 : ℝ) j01, besselJ0 x ≠ 0) :
    j01 ∈ Ioo (2.40482555 : ℝ) 2.40482556 ∧
    (1.44579648 : ℝ) < j01 ^ 2 / 4 ∧ j01 ^ 2 / 4 < 1.44579650 := by
  obtain ⟨hpos_all, _, jStar, hjStar_mem, hjStar_zero, _, _⟩ := besselJ0_first_zero_bracket_tight
  have hlo : (2.40482555 : ℝ) < j01 := by
    by_contra hle
    push Not at hle
    have hgt := hpos_all j01 ⟨hj_pos.le, hle⟩
    linarith
  have hhi : j01 < (2.40482556 : ℝ) := by
    by_contra hge
    push Not at hge
    have hjStar_in : jStar ∈ Ioo (0 : ℝ) j01 := ⟨by linarith [hjStar_mem.1], by linarith [hjStar_mem.2]⟩
    exact hj_min jStar hjStar_in hjStar_zero
  exact ⟨⟨hlo, hhi⟩, by nlinarith, by nlinarith⟩

/-! ## 6. Sharp 1D Dirichlet Poincaré Inequality and 1D FTC Trace Bound (`EXT-1`) -/

/-- Derivative of `z ↦ ‖f z‖²` for a differentiable complex-valued function `f : ℝ → ℂ`. -/
lemma hasDerivAt_norm_sq_complex {f : ℝ → ℂ} {f' : ℂ} {z : ℝ} (hf : HasDerivAt f f' z) :
    HasDerivAt (fun t : ℝ => ‖f t‖ ^ 2) (2 * ((f z).re * f'.re + (f z).im * f'.im)) z := by
  have hre : HasDerivAt (fun t : ℝ => (f t).re) f'.re z := Complex.reCLM.hasFDerivAt.comp_hasDerivAt z hf
  have him : HasDerivAt (fun t : ℝ => (f t).im) f'.im z := Complex.imCLM.hasFDerivAt.comp_hasDerivAt z hf
  have hsq : ∀ t : ℝ, ‖f t‖ ^ 2 = (f t).re ^ 2 + (f t).im ^ 2 := fun t => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h1 := (hre.pow 2).add (him.pow 2)
  convert h1 using 1
  · ext t; exact hsq t
  · ring

/-- Cauchy–Schwarz inequality for `intervalIntegral` of continuous nonnegative real functions. -/
theorem intervalIntegral_cauchy_schwarz {a b : ℝ} (hab : a ≤ b) {g h : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hh : ContinuousOn h (Icc a b)) :
    (∫ z in a..b, g z * h z) ^ 2 ≤ (∫ z in a..b, g z ^ 2) * (∫ z in a..b, h z ^ 2) := by
  have hEq : uIcc a b = Icc a b := uIcc_of_le hab
  have hig2 : IntervalIntegrable (fun z => g z ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  have hih2 : IntervalIntegrable (fun z => h z ^ 2) volume a b :=
    (hh.pow 2).intervalIntegrable_of_Icc hab
  have high : IntervalIntegrable (fun z => g z * h z) volume a b :=
    (hg.mul hh).intervalIntegrable_of_Icc hab
  set A := ∫ z in a..b, g z ^ 2
  set B := ∫ z in a..b, h z ^ 2
  set C := ∫ z in a..b, g z * h z
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hab (fun z _ => sq_nonneg (g z))
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg hab (fun z _ => sq_nonneg (h z))
  have hquad : ∀ t : ℝ, 0 ≤ A + 2 * t * C + t ^ 2 * B := by
    intro t
    have hnn : 0 ≤ ∫ z in a..b, (g z + t * h z) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun z _ => sq_nonneg _)
    have hexp : (fun z => (g z + t * h z) ^ 2) =
        fun z => g z ^ 2 + (2 * t) * (g z * h z) + (t ^ 2) * h z ^ 2 := by
      ext z; ring
    rw [hexp, intervalIntegral.integral_add (hig2.add (high.const_mul _)) (hih2.const_mul _),
      intervalIntegral.integral_add hig2 (high.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    linarith
  by_cases hB0 : B = 0
  · have hC0 : C = 0 := by
      by_contra hne
      have h1 := hquad (-(A + 1) / (2 * C))
      rw [hB0, mul_zero, add_zero] at h1
      have hmul : 2 * (-(A + 1) / (2 * C)) * C = -(A + 1) := by field_simp
      linarith
    rw [hC0, hB0]; norm_num
  · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
    have hmin := hquad (-C / B)
    have hsimp : A + 2 * (-C / B) * C + (-C / B) ^ 2 * B = (A * B - C ^ 2) / B := by
      field_simp; ring
    rw [hsimp, div_nonneg_iff] at hmin
    rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- **Sharp 1D Dirichlet Poincaré inequality (`EXT-1`) for `C¹` complex functions on `[a, b]`:**
if `f : ℝ → ℂ` is `C¹` on `[a, b]` (`a < b`) with `f a = 0` and `f b = 0`, then
`(π / (b - a))² ∫_a^b ‖f z‖² dz ≤ ∫_a^b ‖f' z‖² dz`. -/
theorem poincare_1d_dirichlet_complex {a b : ℝ} (hab : a < b) {f f' : ℝ → ℂ}
    (hf : ∀ z ∈ Icc a b, HasDerivAt f (f' z) z)
    (hf'_cont : ContinuousOn f' (Icc a b))
    (hfa : f a = 0) (hfb : f b = 0) :
    (Real.pi / (b - a)) ^ 2 * (∫ z in a..b, ‖f z‖ ^ 2) ≤ ∫ z in a..b, ‖f' z‖ ^ 2 := by
  set L := b - a
  have hL : 0 < L := sub_pos.mpr hab
  set ω := Real.pi / L
  have hω : 0 < ω := div_pos Real.pi_pos hL
  have hf_cont : ContinuousOn f (Icc a b) := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hfnorm_cont : ContinuousOn (fun z => ‖f z‖ ^ 2) (Icc a b) := (hf_cont.norm).pow 2
  have hf'norm_cont : ContinuousOn (fun z => ‖f' z‖ ^ 2) (Icc a b) := (hf'_cont.norm).pow 2
  -- Obtain uniform upper bounds `M` on `‖f'‖` and `B` on `|‖f'‖² - ω² ‖f‖²|` over `[a, b]`.
  obtain ⟨zM, _, hzM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hf'_cont.norm
  set M := max 1 ‖f' zM‖
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_bound : ∀ z ∈ Icc a b, ‖f' z‖ ≤ M := fun z hz => le_trans (hzM hz) (le_max_right _ _)
  have hdiff_cont : ContinuousOn (fun z => ‖f' z‖ ^ 2 - ω ^ 2 * ‖f z‖ ^ 2) (Icc a b) :=
    hf'norm_cont.sub (continuousOn_const.mul hfnorm_cont)
  obtain ⟨zB, _, hzB⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hdiff_cont.abs
  set B := max 1 |‖f' zB‖ ^ 2 - ω ^ 2 * ‖f zB‖ ^ 2|
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hB_bound : ∀ z ∈ Icc a b, |‖f' z‖ ^ 2 - ω ^ 2 * ‖f z‖ ^ 2| ≤ B := fun z hz =>
    le_trans (hzB hz) (le_max_right _ _)
  -- Mean-value bounds near endpoints: `‖f (a + ε)‖ ≤ M ε` and `‖f (b - ε)‖ ≤ M ε`.
  have hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ‖f x - f y‖ ≤ M * ‖x - y‖ := by
    have hdiffOn : DifferentiableOn ℝ f (Icc a b) := fun z hz => (hf z hz).differentiableAt.differentiableWithinAt
    have hderiv_le : ∀ z ∈ Icc a b, ‖derivWithin f (Icc a b) z‖ ≤ M := by
      intro z hz
      have huniq : UniqueDiffWithinAt ℝ (Icc a b) z := uniqueDiffOn_Icc hab z hz
      rw [(hf z hz).hasDerivWithinAt.derivWithin huniq]
      exact hM_bound z hz
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_derivWithin_le hdiffOn hderiv_le (convex_Icc a b) hy hx
  -- Elementary sine lower bound: `t / 2 ≤ sin t` for `t ∈ [0, 1]`.
  have hsin_lo : ∀ t ∈ Icc (0 : ℝ) 1, t / 2 ≤ Real.sin t := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; simp
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hsub := Real.sin_gt_sub_cube ht_pos
      nlinarith [ht.2, sq_nonneg t]
  -- Define `ψ(z) = ω * cos(ω(z - a)) / sin(ω(z - a))` and `F(z) = ψ(z) * ‖f z‖²` on `(a, b)`.
  let ψ : ℝ → ℝ := fun z => ω * (Real.cos (ω * (z - a)) / Real.sin (ω * (z - a)))
  let F : ℝ → ℝ := fun z => ψ z * ‖f z‖ ^ 2
  have hsin_pos : ∀ z ∈ Ioo a b, 0 < Real.sin (ω * (z - a)) := by
    intro z hz
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos hω (sub_pos.mpr hz.1)
    · have h1 : z - a < L := by dsimp [L]; linarith [hz.2]
      have h2 := mul_lt_mul_of_pos_left h1 hω
      have hR : ω * L = Real.pi := div_mul_cancel₀ Real.pi hL.ne'
      linarith
  have hF_deriv : ∀ z ∈ Ioo a b,
      HasDerivAt F ((‖f' z‖ ^ 2 - ω ^ 2 * ‖f z‖ ^ 2) -
        (((f' z).re - ψ z * (f z).re) ^ 2 + ((f' z).im - ψ z * (f z).im) ^ 2)) z := by
    intro z hz
    have hsin_ne : Real.sin (ω * (z - a)) ≠ 0 := (hsin_pos z hz).ne'
    have hlin : HasDerivAt (fun t : ℝ => ω * (t - a)) ω z := by
      simpa using ((hasDerivAt_id z).sub_const a).const_mul ω
    have hcos : HasDerivAt (fun t : ℝ => Real.cos (ω * (t - a)))
        (-Real.sin (ω * (z - a)) * ω) z :=
      (Real.hasDerivAt_cos _).comp z hlin
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (ω * (t - a)))
        (Real.cos (ω * (z - a)) * ω) z :=
      (Real.hasDerivAt_sin _).comp z hlin
    have hψ : HasDerivAt ψ (-ω ^ 2 - ψ z ^ 2) z := by
      have hq := (hcos.div hsin hsin_ne).const_mul ω
      convert hq using 1
      dsimp [ψ]
      have hpy : Real.sin (ω * (z - a)) ^ 2 + Real.cos (ω * (z - a)) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq _
      field_simp
    have hnorm := hasDerivAt_norm_sq_complex (hf z ⟨hz.1.le, hz.2.le⟩)
    convert hψ.mul hnorm using 1
    have hns1 : ‖f z‖ ^ 2 = (f z).re ^ 2 + (f z).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hns2 : ‖f' z‖ ^ 2 = (f' z).re ^ 2 + (f' z).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hns1, hns2]; ring
  -- Main inequality via contradiction on `δ := ω² ∫ ‖f‖² - ∫ ‖f'‖² > 0`.
  by_contra hlt
  push Not at hlt
  set δ := ω ^ 2 * (∫ z in a..b, ‖f z‖ ^ 2) - ∫ z in a..b, ‖f' z‖ ^ 2
  have hδ_pos : 0 < δ := by linarith
  let ε := min (L / 4) (min (1 / ω) (δ / (4 * (B + 2 * M ^ 2))))
  have hε_pos : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hε_L4 : ε ≤ L / 4 := min_le_left _ _
  have hε_ω : ε ≤ 1 / ω := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_δ : ε ≤ δ / (4 * (B + 2 * M ^ 2)) := le_trans (min_le_right _ _) (min_le_right _ _)
  have haε_lt : a + ε < b - ε := by dsimp [L] at hε_L4; linarith
  have hsub : Icc (a + ε) (b - ε) ⊆ Ioo a b := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  -- Step 1: On `[a + ε, b - ε]`, `F(b - ε) - F(a + ε) ≤ ∫_{a+ε}^{b-ε} (‖f'‖² - ω² ‖f‖²)`.
  have hF_le : F (b - ε) - F (a + ε) ≤ ∫ z in (a + ε)..(b - ε), (‖f' z‖ ^ 2 - ω ^ 2 * ‖f z‖ ^ 2) := by
    have hderiv_cont : ContinuousOn (fun z => (‖f' z‖ ^ 2 - ω ^ 2 * ‖f z‖ ^ 2) -
        (((f' z).re - ψ z * (f z).re) ^ 2 + ((f' z).im - ψ z * (f z).im) ^ 2)) (Icc (a + ε) (b - ε)) := by
      have hψ_cont : ContinuousOn ψ (Icc (a + ε) (b - ε)) := by
        refine continuousOn_const.mul (ContinuousOn.div ?_ ?_ (fun z hz => (hsin_pos z (hsub hz)).ne'))
        · fun_prop
        · fun_prop
      have hsub_cc : Icc (a + ε) (b - ε) ⊆ Icc a b := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hf_re : ContinuousOn (fun z => (f z).re) (Icc (a + ε) (b - ε)) :=
        Complex.continuous_re.comp_continuousOn (hf_cont.mono hsub_cc)
      have hf_im : ContinuousOn (fun z => (f z).im) (Icc (a + ε) (b - ε)) :=
        Complex.continuous_im.comp_continuousOn (hf_cont.mono hsub_cc)
      have hf'_re : ContinuousOn (fun z => (f' z).re) (Icc (a + ε) (b - ε)) :=
        Complex.continuous_re.comp_continuousOn (hf'_cont.mono hsub_cc)
      have hf'_im : ContinuousOn (fun z => (f' z).im) (Icc (a + ε) (b - ε)) :=
        Complex.continuous_im.comp_continuousOn (hf'_cont.mono hsub_cc)
      exact (hdiff_cont.mono hsub_cc).sub
        (((hf'_re.sub (hψ_cont.mul hf_re)).pow 2).add ((hf'_im.sub (hψ_cont.mul hf_im)).pow 2))
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z hz => hF_deriv z (hsub (by rwa [uIcc_of_le haε_lt.le] at hz)))
      (hderiv_cont.intervalIntegrable_of_Icc haε_lt.le)
    rw [← hFTC]
    refine intervalIntegral.integral_mono_on haε_lt.le
      (hderiv_cont.intervalIntegrable_of_Icc haε_lt.le)
      ((hdiff_cont.mono (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)).intervalIntegrable_of_Icc haε_lt.le)
      (fun z _ => by nlinarith [sq_nonneg ((f' z).re - ψ z * (f z).re), sq_nonneg ((f' z).im - ψ z * (f z).im)])
  -- Step 2: Endpoint bounds `|F(a + ε)| ≤ 2 M² ε` and `|F(b - ε)| ≤ 2 M² ε`.
  have hωε_le1 : ω * ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hε_ω hω.le
    rwa [mul_one_div_cancel hω.ne'] at this
  have hsin_ωε : ω * ε / 2 ≤ Real.sin (ω * ε) := hsin_lo (ω * ε) ⟨by positivity, hωε_le1⟩
  have hψ_a : |ψ (a + ε)| ≤ 2 / ε := by
    dsimp [ψ]
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hω, abs_div,
      abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_gt_three]))]
    have hcos1 : |Real.cos (ω * ε)| ≤ 1 := Real.abs_cos_le_one _
    have h1 : |Real.cos (ω * ε)| / Real.sin (ω * ε) ≤ 1 / (ω * ε / 2) :=
      div_le_div₀ zero_le_one hcos1 (by positivity) hsin_ωε
    have h2 := mul_le_mul_of_nonneg_left h1 hω.le
    have hR : ω * (1 / (ω * ε / 2)) = 2 / ε := by field_simp [hω.ne', hε_pos.ne']
    linarith
  have hψ_b : |ψ (b - ε)| ≤ 2 / ε := by
    dsimp [ψ]
    have harg : ω * (b - ε - a) = Real.pi - ω * ε := by
      have h1 : b - ε - a = L - ε := by dsimp [L]; ring
      rw [h1, mul_sub, show ω * L = Real.pi from div_mul_cancel₀ Real.pi hL.ne']
    rw [harg, Real.cos_pi_sub, Real.sin_pi_sub, abs_mul, abs_of_pos hω, abs_div, abs_neg,
      abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_gt_three]))]
    have hcos1 : |Real.cos (ω * ε)| ≤ 1 := Real.abs_cos_le_one _
    have h1 : |Real.cos (ω * ε)| / Real.sin (ω * ε) ≤ 1 / (ω * ε / 2) :=
      div_le_div₀ zero_le_one hcos1 (by positivity) hsin_ωε
    have h2 := mul_le_mul_of_nonneg_left h1 hω.le
    have hR : ω * (1 / (ω * ε / 2)) = 2 / ε := by field_simp [hω.ne', hε_pos.ne']
    linarith
  have hfaε : ‖f (a + ε)‖ ≤ M * ε := by
    have h := hlip (a + ε) ⟨by linarith, by linarith⟩ a ⟨le_rfl, hab.le⟩
    rw [hfa, sub_zero, add_sub_cancel_left, Real.norm_of_nonneg hε_pos.le] at h
    exact h
  have hfbε : ‖f (b - ε)‖ ≤ M * ε := by
    have h := hlip (b - ε) ⟨by linarith, by linarith⟩ b ⟨hab.le, le_rfl⟩
    rw [hfb, sub_zero, show b - ε - b = -ε by ring, Real.norm_eq_abs, abs_neg, abs_of_pos hε_pos] at h
    exact h
  have hFa_abs : |F (a + ε)| ≤ 2 * M ^ 2 * ε := by
    dsimp [F]
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖f (a + ε)‖)]
    have hsq : ‖f (a + ε)‖ ^ 2 ≤ (M * ε) ^ 2 := by nlinarith [norm_nonneg (f (a + ε))]
    have hprod := mul_le_mul hψ_a hsq (sq_nonneg _) (by positivity)
    have hR : (2 / ε) * (M * ε) ^ 2 = 2 * M ^ 2 * ε := by field_simp [hε_pos.ne']
    linarith
  have hFb_abs : |F (b - ε)| ≤ 2 * M ^ 2 * ε := by
    dsimp [F]
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖f (b - ε)‖)]
    have hsq : ‖f (b - ε)‖ ^ 2 ≤ (M * ε) ^ 2 := by nlinarith [norm_nonneg (f (b - ε))]
    have hprod := mul_le_mul hψ_b hsq (sq_nonneg _) (by positivity)
    have hR : (2 / ε) * (M * ε) ^ 2 = 2 * M ^ 2 * ε := by field_simp [hε_pos.ne']
    linarith
  -- Step 3: Split `∫_a^b = ∫_a^{a+ε} + ∫_{a+ε}^{b-ε} + ∫_{b-ε}^b` and bound the two tails by `B ε`.
  have hsplit : (∫ z in a..b, (‖f' z‖ ^ 2 - ω ^ 2 * ‖f z‖ ^ 2)) =
      (∫ z in a..(a + ε), (‖f' z‖ ^ 2 - ω ^ 2 * ‖f z‖ ^ 2)) +
      (∫ z in (a + ε)..(b - ε), (‖f' z‖ ^ 2 - ω ^ 2 * ‖f z‖ ^ 2)) +
      (∫ z in (b - ε)..b, (‖f' z‖ ^ 2 - ω ^ 2 * ‖f z‖ ^ 2)) := by
    have hi1 : IntervalIntegrable (fun z => ‖f' z‖ ^ 2 - ω ^ 2 * ‖f z‖ ^ 2) volume a (a + ε) :=
      (hdiff_cont.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith)
    have hi2 : IntervalIntegrable (fun z => ‖f' z‖ ^ 2 - ω ^ 2 * ‖f z‖ ^ 2) volume (a + ε) (b - ε) :=
      (hdiff_cont.mono (Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable_of_Icc haε_lt.le
    have hi12 : IntervalIntegrable (fun z => ‖f' z‖ ^ 2 - ω ^ 2 * ‖f z‖ ^ 2) volume a (b - ε) :=
      (hdiff_cont.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith)
    have hi3 : IntervalIntegrable (fun z => ‖f' z‖ ^ 2 - ω ^ 2 * ‖f z‖ ^ 2) volume (b - ε) b :=
      (hdiff_cont.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith)
    have h1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have h2 := intervalIntegral.integral_add_adjacent_intervals hi12 hi3
    linarith
  have htail1 : |∫ z in a..(a + ε), (‖f' z‖ ^ 2 - ω ^ 2 * ‖f z‖ ^ 2)| ≤ B * ε := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := B) (f := fun z => ‖f' z‖ ^ 2 - ω ^ 2 * ‖f z‖ ^ 2)
      (a := a) (b := a + ε) (fun z hz => by
        rw [uIoc_of_le (by linarith)] at hz
        simpa [Real.norm_eq_abs] using hB_bound z ⟨hz.1.le, by linarith [hz.2]⟩)
    simpa [Real.norm_eq_abs, abs_of_pos hε_pos] using h
  have htail2 : |∫ z in (b - ε)..b, (‖f' z‖ ^ 2 - ω ^ 2 * ‖f z‖ ^ 2)| ≤ B * ε := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := B) (f := fun z => ‖f' z‖ ^ 2 - ω ^ 2 * ‖f z‖ ^ 2)
      (a := b - ε) (b := b) (fun z hz => by
        rw [uIoc_of_le (by linarith)] at hz
        simpa [Real.norm_eq_abs] using hB_bound z ⟨by linarith [hz.1], hz.2⟩)
    simpa [Real.norm_eq_abs, abs_of_pos hε_pos] using h
  have hfull_eq : (∫ z in a..b, (‖f' z‖ ^ 2 - ω ^ 2 * ‖f z‖ ^ 2)) = -δ := by
    have hi1 : IntervalIntegrable (fun z => ‖f' z‖ ^ 2) volume a b :=
      hf'norm_cont.intervalIntegrable_of_Icc hab.le
    have hi2 : IntervalIntegrable (fun z => ω ^ 2 * ‖f z‖ ^ 2) volume a b :=
      (hfnorm_cont.intervalIntegrable_of_Icc hab.le).const_mul (ω ^ 2)
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
    dsimp [δ]; ring
  have hε_bound : (2 * B + 4 * M ^ 2) * ε ≤ δ / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hε_δ (by positivity : 0 ≤ 2 * B + 4 * M ^ 2)
    have hR : (2 * B + 4 * M ^ 2) * (δ / (4 * (B + 2 * M ^ 2))) = δ / 2 := by
      have hne : B + 2 * M ^ 2 ≠ 0 := by positivity
      field_simp; ring
    linarith
  have h1 := (abs_le.mp hFa_abs).2
  have h2 := (abs_le.mp hFb_abs).1
  have h3 := (abs_le.mp htail1).1
  have h4 := (abs_le.mp htail2).1
  linarith

/-- **1D FTC trace and Cauchy–Schwarz inequality for `C¹` complex functions on `[-H, H]`:**
if `f : ℝ → ℂ` is `C¹` on `[-H, H]` (`H > 0`) with `f(-H) = 0` and `f(H) = 0`, then for every
`z₀ ∈ [-H, H]`,
`‖f z₀‖² ≤ 2 H √(((1/(2H)) ∫_{-H}^H ‖f z‖² dz) * ((1/(2H)) ∫_{-H}^H ‖f' z‖² dz))`,
and moreover `(1/(2H)) ∫_{-H}^H ‖f z‖² dz ≤ sSup ((fun z => ‖f z‖²) '' Icc (-H) H)`. -/
theorem ftc_trace_sup_sq_le_complex {H : ℝ} (hH : 0 < H) {f f' : ℝ → ℂ}
    (hf : ∀ z ∈ Icc (-H) H, HasDerivAt f (f' z) z)
    (hf'_cont : ContinuousOn f' (Icc (-H) H))
    (hfm : f (-H) = 0) (hfp : f H = 0) :
    let wSupSq := sSup ((fun z => ‖f z‖ ^ 2) '' Icc (-H) H)
    let wVolSq := (1 / (2 * H)) * ∫ z in (-H)..H, ‖f z‖ ^ 2
    let dwVolSq := (1 / (2 * H)) * ∫ z in (-H)..H, ‖f' z‖ ^ 2
    (∀ z₀ ∈ Icc (-H) H, ‖f z₀‖ ^ 2 ≤ 2 * H * Real.sqrt (wVolSq * dwVolSq)) ∧
    wSupSq ≤ 2 * H * Real.sqrt (wVolSq * dwVolSq) ∧
    wVolSq ≤ wSupSq := by
  intro wSupSq wVolSq dwVolSq
  have hf_cont : ContinuousOn f (Icc (-H) H) := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hfnorm_cont : ContinuousOn (fun z => ‖f z‖) (Icc (-H) H) := hf_cont.norm
  have hf'norm_cont : ContinuousOn (fun z => ‖f' z‖) (Icc (-H) H) := hf'_cont.norm
  have hprod_cont : ContinuousOn (fun z => ‖f z‖ * ‖f' z‖) (Icc (-H) H) := hfnorm_cont.mul hf'norm_cont
  have hderiv_cont : ContinuousOn (fun z => 2 * ((f z).re * (f' z).re + (f z).im * (f' z).im)) (Icc (-H) H) := by
    have h1 := Complex.continuous_re.comp_continuousOn hf_cont
    have h2 := Complex.continuous_re.comp_continuousOn hf'_cont
    have h3 := Complex.continuous_im.comp_continuousOn hf_cont
    have h4 := Complex.continuous_im.comp_continuousOn hf'_cont
    exact continuousOn_const.mul ((h1.mul h2).add (h3.mul h4))
  have hpt_le : ∀ z : ℝ, |2 * ((f z).re * (f' z).re + (f z).im * (f' z).im)| ≤ 2 * (‖f z‖ * ‖f' z‖) := by
    intro z
    rw [abs_mul, abs_of_pos two_pos]
    have hsq : ((f z).re * (f' z).re + (f z).im * (f' z).im) ^ 2 ≤ (‖f z‖ * ‖f' z‖) ^ 2 := by
      have h1 : ‖f z‖ ^ 2 = (f z).re ^ 2 + (f z).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have h2 : ‖f' z‖ ^ 2 = (f' z).re ^ 2 + (f' z).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [mul_pow, h1, h2]
      nlinarith [sq_nonneg ((f z).re * (f' z).im - (f z).im * (f' z).re)]
    have habs : |(f z).re * (f' z).re + (f z).im * (f' z).im| ≤ ‖f z‖ * ‖f' z‖ := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    linarith
  have hCS_int : (∫ z in (-H)..H, ‖f z‖ * ‖f' z‖) ≤ 2 * H * Real.sqrt (wVolSq * dwVolSq) := by
    have hcs := intervalIntegral_cauchy_schwarz (by linarith : -H ≤ H) hfnorm_cont hf'norm_cont
    have hI1_nn : 0 ≤ ∫ z in (-H)..H, ‖f z‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) (fun z _ => sq_nonneg _)
    have hI2_nn : 0 ≤ ∫ z in (-H)..H, ‖f' z‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) (fun z _ => sq_nonneg _)
    have hle : (∫ z in (-H)..H, ‖f z‖ * ‖f' z‖) ≤
        Real.sqrt ((∫ z in (-H)..H, ‖f z‖ ^ 2) * (∫ z in (-H)..H, ‖f' z‖ ^ 2)) :=
      Real.le_sqrt_of_sq_le hcs
    have hR : 2 * H * Real.sqrt (wVolSq * dwVolSq) =
        Real.sqrt ((∫ z in (-H)..H, ‖f z‖ ^ 2) * (∫ z in (-H)..H, ‖f' z‖ ^ 2)) := by
      dsimp [wVolSq, dwVolSq]
      rw [show (1 / (2 * H)) * (∫ z in (-H)..H, ‖f z‖ ^ 2) * ((1 / (2 * H)) * (∫ z in (-H)..H, ‖f' z‖ ^ 2)) =
          (1 / (2 * H)) ^ 2 * ((∫ z in (-H)..H, ‖f z‖ ^ 2) * (∫ z in (-H)..H, ‖f' z‖ ^ 2)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have hHne : H ≠ 0 := hH.ne'
      field_simp
    linarith
  have hpt : ∀ z₀ ∈ Icc (-H) H, ‖f z₀‖ ^ 2 ≤ 2 * H * Real.sqrt (wVolSq * dwVolSq) := by
    intro z₀ hz₀
    have hL_eq : ‖f z₀‖ ^ 2 = ∫ z in (-H)..z₀, 2 * ((f z).re * (f' z).re + (f z).im * (f' z).im) := by
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun z hz => hasDerivAt_norm_sq_complex (hf z (by
          rw [uIcc_of_le hz₀.1] at hz; exact ⟨hz.1, le_trans hz.2 hz₀.2⟩)))
        ((hderiv_cont.mono (Icc_subset_Icc le_rfl hz₀.2)).intervalIntegrable_of_Icc hz₀.1)
      rw [hfm, norm_zero, zero_pow two_ne_zero, sub_zero] at hFTC
      exact hFTC.symm
    have hR_eq : ‖f z₀‖ ^ 2 = -(∫ z in z₀..H, 2 * ((f z).re * (f' z).re + (f z).im * (f' z).im)) := by
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun z hz => hasDerivAt_norm_sq_complex (hf z (by
          rw [uIcc_of_le hz₀.2] at hz; exact ⟨le_trans hz₀.1 hz.1, hz.2⟩)))
        ((hderiv_cont.mono (Icc_subset_Icc hz₀.1 le_rfl)).intervalIntegrable_of_Icc hz₀.2)
      rw [hfp, norm_zero, zero_pow two_ne_zero, zero_sub] at hFTC
      linarith
    have hL_le : ‖f z₀‖ ^ 2 ≤ 2 * ∫ z in (-H)..z₀, ‖f z‖ * ‖f' z‖ := by
      rw [hL_eq, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hz₀.1
        ((hderiv_cont.mono (Icc_subset_Icc le_rfl hz₀.2)).intervalIntegrable_of_Icc hz₀.1)
        ((continuousOn_const.mul (hprod_cont.mono (Icc_subset_Icc le_rfl hz₀.2))).intervalIntegrable_of_Icc hz₀.1)
        (fun z _ => le_trans (le_abs_self _) (hpt_le z))
    have hR_le : ‖f z₀‖ ^ 2 ≤ 2 * ∫ z in z₀..H, ‖f z‖ * ‖f' z‖ := by
      rw [hR_eq, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hz₀.2
        ((hderiv_cont.mono (Icc_subset_Icc hz₀.1 le_rfl)).neg.intervalIntegrable_of_Icc hz₀.2)
        ((continuousOn_const.mul (hprod_cont.mono (Icc_subset_Icc hz₀.1 le_rfl))).intervalIntegrable_of_Icc hz₀.2)
        (fun z _ => le_trans (neg_le_abs _) (hpt_le z))
    have hi_l : IntervalIntegrable (fun z => ‖f z‖ * ‖f' z‖) volume (-H) z₀ :=
      (hprod_cont.mono (Icc_subset_Icc le_rfl hz₀.2)).intervalIntegrable_of_Icc hz₀.1
    have hi_r : IntervalIntegrable (fun z => ‖f z‖ * ‖f' z‖) volume z₀ H :=
      (hprod_cont.mono (Icc_subset_Icc hz₀.1 le_rfl)).intervalIntegrable_of_Icc hz₀.2
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi_l hi_r
    linarith
  have hne : ((fun z => ‖f z‖ ^ 2) '' Icc (-H) H).Nonempty :=
    ⟨‖f 0‖ ^ 2, 0, ⟨by linarith, hH.le⟩, rfl⟩
  have hbdd : BddAbove ((fun z => ‖f z‖ ^ 2) '' Icc (-H) H) :=
    ⟨2 * H * Real.sqrt (wVolSq * dwVolSq), by rintro _ ⟨z, hz, rfl⟩; exact hpt z hz⟩
  refine ⟨hpt, csSup_le hne (by rintro _ ⟨z, hz, rfl⟩; exact hpt z hz), ?_⟩
  have hint_le : (∫ z in (-H)..H, ‖f z‖ ^ 2) ≤ ∫ _z in (-H)..H, wSupSq := by
    have hi_f : IntervalIntegrable (fun z => ‖f z‖ ^ 2) volume (-H) H :=
      (hfnorm_cont.pow 2).intervalIntegrable_of_Icc (by linarith)
    have hi_c : IntervalIntegrable (fun _ : ℝ => wSupSq) volume (-H) H :=
      intervalIntegrable_const
    exact intervalIntegral.integral_mono_on (by linarith) hi_f hi_c
      (fun z hz => le_csSup hbdd ⟨z, hz, rfl⟩)
  rw [intervalIntegral.integral_const, smul_eq_mul, show H - -H = 2 * H by ring] at hint_le
  dsimp [wVolSq]
  have h1 := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ 1 / (2 * H))
  have hR : 1 / (2 * H) * (2 * H * wSupSq) = wSupSq := by field_simp [hH.ne']
  linarith

end LiquidMetalMHD
