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

end LiquidMetalMHD
