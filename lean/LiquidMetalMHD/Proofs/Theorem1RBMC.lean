-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LiquidMetalMHD.Defs
public import LiquidMetalMHD.Proofs.Lemma21PrimalDual
public import LiquidMetalMHD.Proofs.AnalyticFoundations

/-!
# LiquidMetalMHD.Proofs.Theorem1RBMC — Standalone Estimates and Conditional Reductions for Theorem 1

Proves standalone algebraic/ODE/calculus pieces and conditional reductions drawn from
**Theorem 1 (`thm:rbmc`)** of version 1 of the paper (full PDE Theorem 1 remains open in Lean):
- **Part (a)(i):** Pointwise complex unimodular-gauge derivative identity and norm equality for
  differentiable `w_hat` at `cos θ ≠ 0` (the integrated modal Joule floor is not derived here).
- **Part (a)(ii):** Pointwise 3D cross-product cancellation `j = 0` for 2D `x`-aligned rolls at
  `θ = π/2`, existence of `δ_x ∈ (0, L_x/2]` achieving `8/L_x² + (4/√3)(√Q/L_x)` for `L_x > 0`,
  `Q ≥ 0` (no bound on `Ra_c`, optimality claim, or `O(Q^{3/4})` sidewall escape), and the
  conditional conducting-endwall combined modal inequality given `hJ_floor`, `hT_floor`, and
  finished `hVisc_floor` (`Ra_c` and cases A–C are not formalized).
- **Part (a)(iii):** Unconditional proof `Ra_c_FS_zero` (`Ra_c^FS(0) = (27/4) π⁴`) and
  conditional conduction lockout `Nu = 1` for `Ra ≤ Ra_c^FS(Q cos² θ)` given `RBMCModalBalance`.
- **Part (a)(iv):** Conditional uniform discrete-lattice `Ra` barrier and `δ` bound given the
  evaluated Step 1.4 roll inequality `hSpec` for every positive lattice index (`𝒬_{τ,b}` and
  `Nu_bound = Ω(Ra^{1/2})` are not formalized).
- **Part (b)(i):** Boundary-matrix ordering `0 < M₀₁ < M₀₀` and nonnegativity `0 ≤ M₀₀ h_B(z') -
  M₀₁ h_B(1 - z')` on `[0, 1]` for `0 < αm < αp` (Green kernels `G_NS`, `G_FS` and strict
  `0 < G_NS < G_FS` are not defined in Lean), plus the conditional vertical-field Nusselt
  ceiling given `hLockout` and `hBL`.
- **Part (b)(ii):** Conditional oblique-tilt Nusselt ceiling given `hBg`, and a separate
  bounded-operator modal estimate on `ObliquePoloidalMode H` (not linked to `hBg`).
- **Part (c):** Finite-`Pr` semigroup eigenvalue lower bound (`finite_pr_semigroup_eigenvalue_lb`,
  for `Pr, Q > 0`, `m ≥ π`, `k ≥ 0`) and conditional finite-`Pr` Nusselt ceiling given
  `hLockout` and `hSplit`.
-/

@[expose] public section

noncomputable section

namespace LiquidMetalMHD

open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace BigOperators

/-! ## Part (a)(i): Pointwise Unimodular-Gauge Derivative Identity -/

/-- **Theorem 1(a)(i) — Exact unimodular-gauge derivative identity (Step 1.1):**
for `θ ∈ [0, π/2)`, `kx ∈ ℝ`, and any differentiable complex vertical-velocity mode `w_hat`,
`cos θ · w_hat'(z) + i kx sin θ · w_hat(z) = cos θ · exp(-i kx (tan θ) z) · (unimodularGauge kx θ w_hat)'(z)`,
so `‖cos θ · w_hat'(z) + i kx sin θ · w_hat(z)‖² = cos² θ · ‖(unimodularGauge kx θ w_hat)'(z)‖²`. -/
theorem theorem1_part_a_i_unimodular_identity {kx θ z : ℝ} {w_hat : ℝ → ℂ} {w' : ℂ}
    (hθ : Real.cos θ ≠ 0) (hw : HasDerivAt w_hat w' z) :
    let wtilde := unimodularGauge kx θ w_hat
    let wtilde' := Complex.exp (Complex.I * ((kx * Real.tan θ * z : ℝ) : ℂ)) *
      (w' + Complex.I * ((kx * Real.tan θ : ℝ) : ℂ) * w_hat z)
    HasDerivAt wtilde wtilde' z ∧
    ((Real.cos θ : ℂ) * w' + Complex.I * ((kx * Real.sin θ : ℝ) : ℂ) * w_hat z) =
      (Real.cos θ : ℂ) * Complex.exp (-(Complex.I * ((kx * Real.tan θ * z : ℝ) : ℂ))) * wtilde' ∧
    ‖(Real.cos θ : ℂ) * w' + Complex.I * ((kx * Real.sin θ : ℝ) : ℂ) * w_hat z‖ ^ 2 =
      Real.cos θ ^ 2 * ‖wtilde'‖ ^ 2 := by
  intro wtilde wtilde'
  have hlin : HasDerivAt (fun t : ℝ => Complex.I * ((kx * Real.tan θ * t : ℝ) : ℂ))
      (Complex.I * ((kx * Real.tan θ : ℝ) : ℂ)) z := by
    have h1 : HasDerivAt (fun t : ℝ => kx * Real.tan θ * t) (kx * Real.tan θ) z := by
      simpa using (hasDerivAt_id z).const_mul (kx * Real.tan θ)
    have h2 : HasDerivAt (fun t : ℝ => ((kx * Real.tan θ * t : ℝ) : ℂ))
        ((kx * Real.tan θ : ℝ) : ℂ) z := h1.ofReal_comp
    exact h2.const_mul Complex.I
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((kx * Real.tan θ * t : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((kx * Real.tan θ * z : ℝ) : ℂ)) *
        (Complex.I * ((kx * Real.tan θ : ℝ) : ℂ))) z :=
    hlin.cexp
  have hprod : HasDerivAt wtilde wtilde' z := by
    convert hexp.mul hw using 1
    · ext t; rfl
    · dsimp only [wtilde']; ring
  have hcos_tan : (Real.cos θ : ℂ) * ((kx * Real.tan θ : ℝ) : ℂ) = ((kx * Real.sin θ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hθ]
  have hEq : (Real.cos θ : ℂ) * w' + Complex.I * ((kx * Real.sin θ : ℝ) : ℂ) * w_hat z =
      (Real.cos θ : ℂ) * Complex.exp (-(Complex.I * ((kx * Real.tan θ * z : ℝ) : ℂ))) * wtilde' := by
    dsimp [wtilde']
    have hcancel : Complex.exp (-(Complex.I * ((kx * Real.tan θ * z : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((kx * Real.tan θ * z : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    calc (Real.cos θ : ℂ) * w' + Complex.I * ((kx * Real.sin θ : ℝ) : ℂ) * w_hat z
        = (Real.cos θ : ℂ) * w' + Complex.I * ((Real.cos θ : ℂ) * ((kx * Real.tan θ : ℝ) : ℂ)) * w_hat z := by
          rw [hcos_tan]
      _ = (Real.cos θ : ℂ) * 1 * (w' + Complex.I * ((kx * Real.tan θ : ℝ) : ℂ) * w_hat z) := by ring
      _ = (Real.cos θ : ℂ) * (Complex.exp (-(Complex.I * ((kx * Real.tan θ * z : ℝ) : ℂ))) *
            Complex.exp (Complex.I * ((kx * Real.tan θ * z : ℝ) : ℂ))) *
            (w' + Complex.I * ((kx * Real.tan θ : ℝ) : ℂ) * w_hat z) := by rw [hcancel]
      _ = (Real.cos θ : ℂ) * Complex.exp (-(Complex.I * ((kx * Real.tan θ * z : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * ((kx * Real.tan θ * z : ℝ) : ℂ)) *
              (w' + Complex.I * ((kx * Real.tan θ : ℝ) : ℂ) * w_hat z)) := by ring
  refine ⟨hprod, hEq, ?_⟩
  rw [hEq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hunit : ‖Complex.exp (-(Complex.I * ((kx * Real.tan θ * z : ℝ) : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  rw [hunit, mul_one, mul_pow, sq_abs]

/-! ## Part (a)(ii): Angular Dichotomy at `θ = π/2` and Bounded-Box Criteria -/

/-- **Theorem 1(a)(ii) — Exact zero-Joule 2D horizontal-field roll at `θ = π/2`:**
for any 2D roll aligned with `bhat = e_x`, `u = (0, ∂_z ψ, -∂_y ψ)`, we have
`u × e_x = -(0, ∂_y ψ, ∂_z ψ) = -∇ψ`, so `ϕ̃ = -ψ` yields `j = -∇ϕ̃ + u × e_x = 0` identically. -/
theorem theorem1_part_a_ii_horizontal_roll_escape (dψ_dy dψ_dz : ℝ) :
    let u : Vec3 := WithLp.toLp 2 ![0, dψ_dz, -dψ_dy]
    let gradψ : Vec3 := WithLp.toLp 2 ![0, dψ_dy, dψ_dz]
    cross3 u exVec = -gradψ ∧ -(-gradψ) + cross3 u exVec = 0 := by
  intro u gradψ
  have hcross : cross3 u exVec = -gradψ := by
    ext i
    fin_cases i <;> simp [u, gradψ, cross3, exVec, crossProduct]
  refine ⟨hcross, ?_⟩
  rw [hcross, neg_neg, add_neg_cancel]

/-- **Theorem 1(a)(ii) — Bounded-box insulating `x`-endwall cutoff estimate (Step 1.2(i)):**
for any `L_x > 0`, `Q ≥ 0`, choosing `δ_x = L_x / 2` (if `Q = 0`) or `min(L_x / 2, √(3 / Q))`
(if `Q > 0`) yields `2 / (L_x δ_x) + 2 Q δ_x / (3 L_x) ≤ 8 / L_x² + (4 / √3) (√Q / L_x)`
(no bound on `Ra_c` or optimality claim is formalized here). -/
theorem theorem1_part_a_ii_box_insulating_opt {L_x Q : ℝ} (hLx : 0 < L_x) (hQ : 0 ≤ Q) :
    ∃ δ_x ∈ Ioc (0 : ℝ) (L_x / 2),
      2 / (L_x * δ_x) + 2 * Q * δ_x / (3 * L_x) ≤
        8 / L_x ^ 2 + (4 / Real.sqrt 3) * (Real.sqrt Q / L_x) := by
  rcases eq_or_lt_of_le hQ with rfl | hQpos
  · refine ⟨L_x / 2, ⟨half_pos hLx, le_rfl⟩, ?_⟩
    simp only [mul_zero, zero_mul, zero_div, add_zero, Real.sqrt_zero]
    have hLxne : L_x ≠ 0 := hLx.ne'
    have hL : 2 / (L_x * (L_x / 2)) = 4 / L_x ^ 2 := by field_simp; ring
    rw [hL]
    have hnn : 0 ≤ 4 / L_x ^ 2 := by positivity
    have h8 : 8 / L_x ^ 2 = 4 / L_x ^ 2 + 4 / L_x ^ 2 := by ring
    linarith
  · let δ := min (L_x / 2) (Real.sqrt (3 / Q))
    have hδ_pos : 0 < δ := lt_min (half_pos hLx) (Real.sqrt_pos.mpr (by positivity))
    refine ⟨δ, ⟨hδ_pos, min_le_left _ _⟩, ?_⟩
    by_cases hcase : L_x / 2 ≤ Real.sqrt (3 / Q)
    · have hδeq : δ = L_x / 2 := min_eq_left hcase
      rw [hδeq]
      have hQle : Q * (L_x / 2) ^ 2 ≤ 3 := by
        have hsq := sq_le_sq' (by linarith [half_pos hLx, Real.sqrt_nonneg (3 / Q)]) hcase
        rw [Real.sq_sqrt (by positivity), le_div_iff₀ hQpos] at hsq
        linarith
      have h1 : 2 / (L_x * (L_x / 2)) = 4 / L_x ^ 2 := by field_simp [hLx.ne']; ring
      have h2 : 2 * Q * (L_x / 2) / (3 * L_x) ≤ 4 / L_x ^ 2 := by
        have hLxne : L_x ≠ 0 := hLx.ne'
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hQle]
      have hnn : 0 ≤ (4 / Real.sqrt 3) * (Real.sqrt Q / L_x) := by positivity
      have h8 : 8 / L_x ^ 2 = 4 / L_x ^ 2 + 4 / L_x ^ 2 := by ring
      linarith
    · push Not at hcase
      have hδeq : δ = Real.sqrt (3 / Q) := min_eq_right hcase.le
      rw [hδeq]
      have hEq : 2 / (L_x * Real.sqrt (3 / Q)) + 2 * Q * Real.sqrt (3 / Q) / (3 * L_x) =
          (4 / Real.sqrt 3) * (Real.sqrt Q / L_x) := by
        rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
        have hQsq : Real.sqrt Q * Real.sqrt Q = Q := Real.mul_self_sqrt hQpos.le
        have h3sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        have hQne : Real.sqrt Q ≠ 0 := (Real.sqrt_pos.mpr hQpos).ne'
        have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hLxne : L_x ≠ 0 := hLx.ne'
        field_simp
        nlinarith [hQsq, h3sq]
      rw [hEq]
      linarith [show 0 ≤ 8 / L_x ^ 2 by positivity]

/-- **Theorem 1(a)(ii) — Conditional conducting-endwall combined modal inequality (Step 1.2):**
for `L_x > 0`, `Q ≥ 0`, `k_x ≥ π / L_x`, nonnegative modal energies, and summability, given
Step 1.2 floors `hJ_floor`, `hT_floor` and the finished viscous product inequality `hVisc_floor`
(which supplies the `π⁴ (1 + L_x⁻²)` viscous half), proves the magnetic half and adds them
(`Ra_c` and boundary-condition cases A–C are not formalized). -/
theorem theorem1_part_a_ii_box_conducting_lb {ι : Type*}
    {L_x Q gradU2 J_u gradT2 : ℝ} (hLx : 0 < L_x) (hQ : 0 ≤ Q)
    (kx ky w2 t2 : ι → ℝ)
    (hkx : ∀ i, Real.pi / L_x ≤ kx i)
    (hw2 : ∀ i, 0 ≤ w2 i) (ht2 : ∀ i, 0 ≤ t2 i)
    (hSumJ : Summable fun i => (kx i ^ 2 / (kx i ^ 2 + ky i ^ 2)) * w2 i)
    (hSumT : Summable fun i => (Real.pi ^ 2 + kx i ^ 2 + ky i ^ 2) * t2 i)
    (hSumWT : Summable fun i => Real.sqrt (w2 i) * Real.sqrt (t2 i))
    (hJ_floor : (∑' i, (kx i ^ 2 / (kx i ^ 2 + ky i ^ 2)) * w2 i) ≤ J_u)
    (hT_floor : (∑' i, (Real.pi ^ 2 + kx i ^ 2 + ky i ^ 2) * t2 i) ≤ gradT2)
    (hVisc_floor : Real.pi ^ 4 * (1 + L_x ^ (-2 : ℤ)) * (∑' i, Real.sqrt (w2 i) * Real.sqrt (t2 i)) ^ 2 ≤
      gradT2 * gradU2) :
    (Real.pi ^ 2 * Q / L_x ^ 2 + Real.pi ^ 4 * (1 + L_x ^ (-2 : ℤ))) *
        (∑' i, Real.sqrt (w2 i) * Real.sqrt (t2 i)) ^ 2 ≤
      gradT2 * (gradU2 + Q * J_u) := by
  -- Show `(π² / L_x²) (∑ √w2 √t2)² ≤ J_u * gradT2` via Cauchy–Schwarz across modes
  have hCS_mode : ∀ i,
      Real.sqrt (w2 i) * Real.sqrt (t2 i) ≤
        (L_x / Real.pi) *
          Real.sqrt ((kx i ^ 2 / (kx i ^ 2 + ky i ^ 2)) * w2 i) *
          Real.sqrt ((Real.pi ^ 2 + kx i ^ 2 + ky i ^ 2) * t2 i) := by
    intro i
    have hkx_pos : 0 < kx i := lt_of_lt_of_le (by positivity) (hkx i)
    have hden_pos : 0 < kx i ^ 2 + ky i ^ 2 := by positivity
    have hkx_sq : Real.pi ^ 2 / L_x ^ 2 ≤ kx i ^ 2 := by
      have := sq_le_sq' (by linarith [show 0 < Real.pi / L_x by positivity]) (hkx i)
      rwa [div_pow] at this
    have hratio : 1 ≤ (L_x ^ 2 / Real.pi ^ 2) *
        ((kx i ^ 2 / (kx i ^ 2 + ky i ^ 2)) * (Real.pi ^ 2 + kx i ^ 2 + ky i ^ 2)) := by
      have h1 : kx i ^ 2 + ky i ^ 2 ≤ Real.pi ^ 2 + kx i ^ 2 + ky i ^ 2 := by linarith [sq_nonneg Real.pi]
      have h2 : 1 ≤ (Real.pi ^ 2 + kx i ^ 2 + ky i ^ 2) / (kx i ^ 2 + ky i ^ 2) :=
        (one_le_div hden_pos).mpr h1
      have h3 : 1 ≤ (L_x ^ 2 / Real.pi ^ 2) * kx i ^ 2 := by
        have := mul_le_mul_of_nonneg_left hkx_sq (by positivity : 0 ≤ L_x ^ 2 / Real.pi ^ 2)
        have hL : (L_x ^ 2 / Real.pi ^ 2) * (Real.pi ^ 2 / L_x ^ 2) = 1 := by
          have hLx2 : L_x ^ 2 ≠ 0 := pow_ne_zero 2 hLx.ne'
          have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
          field_simp
        linarith
      have hprod : 1 ≤ ((L_x ^ 2 / Real.pi ^ 2) * kx i ^ 2) *
          ((Real.pi ^ 2 + kx i ^ 2 + ky i ^ 2) / (kx i ^ 2 + ky i ^ 2)) :=
        one_le_mul_of_one_le_of_one_le h3 h2
      have hEq : ((L_x ^ 2 / Real.pi ^ 2) * kx i ^ 2) *
          ((Real.pi ^ 2 + kx i ^ 2 + ky i ^ 2) / (kx i ^ 2 + ky i ^ 2)) =
          (L_x ^ 2 / Real.pi ^ 2) *
            ((kx i ^ 2 / (kx i ^ 2 + ky i ^ 2)) * (Real.pi ^ 2 + kx i ^ 2 + ky i ^ 2)) := by ring
      linarith
    have hsq : (Real.sqrt (w2 i) * Real.sqrt (t2 i)) ^ 2 ≤
        ((L_x / Real.pi) *
          Real.sqrt ((kx i ^ 2 / (kx i ^ 2 + ky i ^ 2)) * w2 i) *
          Real.sqrt ((Real.pi ^ 2 + kx i ^ 2 + ky i ^ 2) * t2 i)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt (hw2 i), Real.sq_sqrt (ht2 i),
        Real.sq_sqrt (by positivity [hw2 i]), Real.sq_sqrt (by positivity [ht2 i])]
      have hmul := mul_le_mul_of_nonneg_right hratio (mul_nonneg (hw2 i) (ht2 i))
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  -- Cauchy–Schwarz on `tsum`: for any `t > 0`, `a_i b_i ≤ (t/2) a_i² + (1/(2t)) b_i²`
  have hJ_nn : 0 ≤ ∑' i, (kx i ^ 2 / (kx i ^ 2 + ky i ^ 2)) * w2 i :=
    tsum_nonneg fun i => by positivity [hw2 i]
  have hT_nn : 0 ≤ ∑' i, (Real.pi ^ 2 + kx i ^ 2 + ky i ^ 2) * t2 i :=
    tsum_nonneg fun i => by positivity [ht2 i]
  have hCS_tsum : (∑' i, Real.sqrt (w2 i) * Real.sqrt (t2 i)) ^ 2 ≤
      (L_x / Real.pi) ^ 2 *
        (∑' i, (kx i ^ 2 / (kx i ^ 2 + ky i ^ 2)) * w2 i) *
        (∑' i, (Real.pi ^ 2 + kx i ^ 2 + ky i ^ 2) * t2 i) := by
    let A := ∑' i, (kx i ^ 2 / (kx i ^ 2 + ky i ^ 2)) * w2 i
    let B := ∑' i, (Real.pi ^ 2 + kx i ^ 2 + ky i ^ 2) * t2 i
    have hSum_le : ∀ α > 0, (∑' i, Real.sqrt (w2 i) * Real.sqrt (t2 i)) ≤
        (L_x / Real.pi) * ((α / 2) * A + (1 / (2 * α)) * B) := by
      intro α hα
      have hpt : ∀ i, Real.sqrt (w2 i) * Real.sqrt (t2 i) ≤
          (L_x / Real.pi) * ((α / 2) * ((kx i ^ 2 / (kx i ^ 2 + ky i ^ 2)) * w2 i) +
            (1 / (2 * α)) * ((Real.pi ^ 2 + kx i ^ 2 + ky i ^ 2) * t2 i)) := by
        intro i
        have ha_nn : 0 ≤ (kx i ^ 2 / (kx i ^ 2 + ky i ^ 2)) * w2 i := by positivity [hw2 i]
        have hb_nn : 0 ≤ (Real.pi ^ 2 + kx i ^ 2 + ky i ^ 2) * t2 i := by positivity [ht2 i]
        have hamgm : Real.sqrt ((kx i ^ 2 / (kx i ^ 2 + ky i ^ 2)) * w2 i) *
            Real.sqrt ((Real.pi ^ 2 + kx i ^ 2 + ky i ^ 2) * t2 i) ≤
            (α / 2) * ((kx i ^ 2 / (kx i ^ 2 + ky i ^ 2)) * w2 i) +
            (1 / (2 * α)) * ((Real.pi ^ 2 + kx i ^ 2 + ky i ^ 2) * t2 i) := by
          have hsq : 0 ≤ (Real.sqrt (α / 2) * Real.sqrt ((kx i ^ 2 / (kx i ^ 2 + ky i ^ 2)) * w2 i) -
              Real.sqrt (1 / (2 * α)) * Real.sqrt ((Real.pi ^ 2 + kx i ^ 2 + ky i ^ 2) * t2 i)) ^ 2 :=
            sq_nonneg _
          rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt ha_nn,
            Real.sq_sqrt (by positivity), Real.sq_sqrt hb_nn] at hsq
          have hprod : 2 * (Real.sqrt (α / 2) * Real.sqrt ((kx i ^ 2 / (kx i ^ 2 + ky i ^ 2)) * w2 i)) *
              (Real.sqrt (1 / (2 * α)) * Real.sqrt ((Real.pi ^ 2 + kx i ^ 2 + ky i ^ 2) * t2 i)) =
              Real.sqrt ((kx i ^ 2 / (kx i ^ 2 + ky i ^ 2)) * w2 i) *
              Real.sqrt ((Real.pi ^ 2 + kx i ^ 2 + ky i ^ 2) * t2 i) := by
            have h1 : Real.sqrt (α / 2) * Real.sqrt (1 / (2 * α)) = 1 / 2 := by
              rw [← Real.sqrt_mul (by positivity),
                show α / 2 * (1 / (2 * α)) = (1 / 2 : ℝ) ^ 2 by field_simp [hα.ne'],
                Real.sqrt_sq (by norm_num)]
            have h2 : 2 * (Real.sqrt (α / 2) * Real.sqrt ((kx i ^ 2 / (kx i ^ 2 + ky i ^ 2)) * w2 i)) *
                (Real.sqrt (1 / (2 * α)) * Real.sqrt ((Real.pi ^ 2 + kx i ^ 2 + ky i ^ 2) * t2 i)) =
                2 * (Real.sqrt (α / 2) * Real.sqrt (1 / (2 * α))) *
                  (Real.sqrt ((kx i ^ 2 / (kx i ^ 2 + ky i ^ 2)) * w2 i) *
                  Real.sqrt ((Real.pi ^ 2 + kx i ^ 2 + ky i ^ 2) * t2 i)) := by ring
            rw [h2, h1]; ring
          linarith
        have hmul := mul_le_mul_of_nonneg_left hamgm (by positivity : 0 ≤ L_x / Real.pi)
        linarith [hCS_mode i]
      have hS_rhs : Summable (fun i => (L_x / Real.pi) *
          ((α / 2) * ((kx i ^ 2 / (kx i ^ 2 + ky i ^ 2)) * w2 i) +
            (1 / (2 * α)) * ((Real.pi ^ 2 + kx i ^ 2 + ky i ^ 2) * t2 i))) :=
        ((hSumJ.mul_left _).add (hSumT.mul_left _)).mul_left _
      calc ∑' i, Real.sqrt (w2 i) * Real.sqrt (t2 i)
          ≤ ∑' i, (L_x / Real.pi) *
              ((α / 2) * ((kx i ^ 2 / (kx i ^ 2 + ky i ^ 2)) * w2 i) +
                (1 / (2 * α)) * ((Real.pi ^ 2 + kx i ^ 2 + ky i ^ 2) * t2 i)) :=
            hSumWT.tsum_le_tsum hpt hS_rhs
        _ = (L_x / Real.pi) * ((α / 2) * A + (1 / (2 * α)) * B) := by
            rw [tsum_mul_left, Summable.tsum_add (hSumJ.mul_left _) (hSumT.mul_left _),
              tsum_mul_left, tsum_mul_left]
    by_cases hA0 : A = 0
    · have hS0 : (∑' i, Real.sqrt (w2 i) * Real.sqrt (t2 i)) ≤ 0 := by
        by_contra hpos
        push Not at hpos
        let S := ∑' i, Real.sqrt (w2 i) * Real.sqrt (t2 i)
        have hSpos : 0 < S := hpos
        let α := (L_x / Real.pi) * B / S + 1
        have hα : 0 < α := by positivity [hT_nn]
        have hle := hSum_le α hα
        rw [hA0, mul_zero, zero_add] at hle
        have hlt : (L_x / Real.pi) * (1 / (2 * α) * B) < S := by
          have hB1 : (L_x / Real.pi) * B < 2 * α * S := by
            have hEq : α * S = (L_x / Real.pi) * B + S := by dsimp [α]; field_simp [hSpos.ne']
            linarith [show 0 ≤ (L_x / Real.pi) * B by positivity [hT_nn]]
          have hrew : (L_x / Real.pi) * (1 / (2 * α) * B) = ((L_x / Real.pi) * B) / (2 * α) := by ring
          rw [hrew, div_lt_iff₀ (by positivity)]
          linarith
        linarith
      have hSnn : 0 ≤ ∑' i, Real.sqrt (w2 i) * Real.sqrt (t2 i) :=
        tsum_nonneg fun i => by positivity
      have hSeq : (∑' i, Real.sqrt (w2 i) * Real.sqrt (t2 i)) = 0 := le_antisymm hS0 hSnn
      rw [hSeq, zero_pow two_ne_zero]; positivity [hJ_nn, hT_nn]
    · by_cases hB0 : B = 0
      · have hS0 : (∑' i, Real.sqrt (w2 i) * Real.sqrt (t2 i)) ≤ 0 := by
          by_contra hpos
          push Not at hpos
          let S := ∑' i, Real.sqrt (w2 i) * Real.sqrt (t2 i)
          have hSpos : 0 < S := hpos
          have hApos : 0 < A := lt_of_le_of_ne hJ_nn (Ne.symm hA0)
          let α := S / (2 * (L_x / Real.pi) * A)
          have hα : 0 < α := by positivity
          have hle := hSum_le α hα
          rw [hB0, mul_zero, add_zero] at hle
          have hval : (L_x / Real.pi) * (α / 2 * A) = S / 4 := by
            dsimp [α]; field_simp [hLx.ne', Real.pi_ne_zero, hApos.ne']; ring
          linarith
        have hSnn : 0 ≤ ∑' i, Real.sqrt (w2 i) * Real.sqrt (t2 i) :=
          tsum_nonneg fun i => by positivity
        have hSeq : (∑' i, Real.sqrt (w2 i) * Real.sqrt (t2 i)) = 0 := le_antisymm hS0 hSnn
        rw [hSeq, zero_pow two_ne_zero]; positivity [hJ_nn, hT_nn]
      · have hApos : 0 < A := lt_of_le_of_ne hJ_nn (Ne.symm hA0)
        have hBpos : 0 < B := lt_of_le_of_ne hT_nn (Ne.symm hB0)
        have hle := hSum_le (Real.sqrt (B / A)) (Real.sqrt_pos.mpr (div_pos hBpos hApos))
        have hval : (Real.sqrt (B / A) / 2) * A + (1 / (2 * Real.sqrt (B / A))) * B =
            Real.sqrt (A * B) := by
          rw [Real.sqrt_div hBpos.le, Real.sqrt_mul hApos.le]
          have hAsq : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hApos.le
          have hBsq : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hBpos.le
          have hAne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hApos).ne'
          have hBne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hBpos).ne'
          field_simp
          nlinarith [hAsq, hBsq]
        rw [hval] at hle
        have hSnn : 0 ≤ ∑' i, Real.sqrt (w2 i) * Real.sqrt (t2 i) :=
          tsum_nonneg fun i => by positivity
        have hsq := sq_le_sq' (by linarith) hle
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hJ_nn hT_nn)] at hsq
        linarith
  have hJT : (Real.pi ^ 2 / L_x ^ 2) * (∑' i, Real.sqrt (w2 i) * Real.sqrt (t2 i)) ^ 2 ≤
      gradT2 * J_u := by
    have h1 : (L_x / Real.pi) ^ 2 * (∑' i, (kx i ^ 2 / (kx i ^ 2 + ky i ^ 2)) * w2 i) *
        (∑' i, (Real.pi ^ 2 + kx i ^ 2 + ky i ^ 2) * t2 i) ≤
        (L_x / Real.pi) ^ 2 * J_u * gradT2 := by
      have hJ_le : 0 ≤ J_u := le_trans hJ_nn hJ_floor
      nlinarith [mul_le_mul hJ_floor hT_floor hT_nn hJ_le, show 0 ≤ (L_x / Real.pi) ^ 2 by positivity]
    have h2 := le_trans hCS_tsum h1
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ Real.pi ^ 2 / L_x ^ 2)
    have hR : (Real.pi ^ 2 / L_x ^ 2) * ((L_x / Real.pi) ^ 2 * J_u * gradT2) = gradT2 * J_u := by
      have hLx2 : L_x ^ 2 ≠ 0 := pow_ne_zero 2 hLx.ne'
      have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
      rw [div_pow]; field_simp
    linarith
  have hQJT := mul_le_mul_of_nonneg_left hJT hQ
  have hL : (Real.pi ^ 2 * Q / L_x ^ 2 + Real.pi ^ 4 * (1 + L_x ^ (-2 : ℤ))) *
        (∑' i, Real.sqrt (w2 i) * Real.sqrt (t2 i)) ^ 2 =
      Q * (Real.pi ^ 2 / L_x ^ 2 * (∑' i, Real.sqrt (w2 i) * Real.sqrt (t2 i)) ^ 2) +
        Real.pi ^ 4 * (1 + L_x ^ (-2 : ℤ)) * (∑' i, Real.sqrt (w2 i) * Real.sqrt (t2 i)) ^ 2 := by ring
  have hR : gradT2 * (gradU2 + Q * J_u) = gradT2 * gradU2 + Q * (gradT2 * J_u) := by ring
  linarith

/-! ## Part (a)(iii): All-Pr Nonlinear Oblique Conduction Lockout (`eq:t1_lockout`) -/

/-- Exact value `Ra_c^FS(0) = (27/4) π⁴` (achieved at `k² = π² / 2`). -/
theorem Ra_c_FS_zero : Ra_c_FS 0 = (27 / 4 : ℝ) * Real.pi ^ 4 := by
  unfold Ra_c_FS Ra_c_FS_mode
  have hlb : ∀ k > 0, (27 / 4 : ℝ) * Real.pi ^ 4 ≤
      (Real.pi ^ 2 + k ^ 2) * ((Real.pi ^ 2 + k ^ 2) ^ 2 + Real.pi ^ 2 * 0) / k ^ 2 := by
    intro k hk
    rw [mul_zero, add_zero, le_div_iff₀ (sq_pos_of_pos hk)]
    have hdiff : (Real.pi ^ 2 + k ^ 2) * (Real.pi ^ 2 + k ^ 2) ^ 2 -
        (27 / 4 : ℝ) * Real.pi ^ 4 * k ^ 2 =
        (2 * k ^ 2 - Real.pi ^ 2) ^ 2 * (k ^ 2 + 4 * Real.pi ^ 2) / 4 := by ring
    have hnn : 0 ≤ (2 * k ^ 2 - Real.pi ^ 2) ^ 2 * (k ^ 2 + 4 * Real.pi ^ 2) / 4 := by positivity
    linarith
  have hne : ((fun k : ℝ => (Real.pi ^ 2 + k ^ 2) * ((Real.pi ^ 2 + k ^ 2) ^ 2 + Real.pi ^ 2 * 0) / k ^ 2) ''
      Ioi 0).Nonempty := ⟨_, ⟨1, zero_lt_one, rfl⟩⟩
  have hbdd : BddBelow ((fun k : ℝ => (Real.pi ^ 2 + k ^ 2) * ((Real.pi ^ 2 + k ^ 2) ^ 2 + Real.pi ^ 2 * 0) / k ^ 2) ''
      Ioi 0) := ⟨(27 / 4 : ℝ) * Real.pi ^ 4, by rintro _ ⟨k, hk, rfl⟩; exact hlb k hk⟩
  apply le_antisymm
  · let k₀ := Real.pi / Real.sqrt 2
    have hk₀ : 0 < k₀ := by dsimp [k₀]; positivity
    have hmem : (Real.pi ^ 2 + k₀ ^ 2) * ((Real.pi ^ 2 + k₀ ^ 2) ^ 2 + Real.pi ^ 2 * 0) / k₀ ^ 2 ∈
        ((fun k : ℝ => (Real.pi ^ 2 + k ^ 2) * ((Real.pi ^ 2 + k ^ 2) ^ 2 + Real.pi ^ 2 * 0) / k ^ 2) ''
          Ioi 0) := ⟨k₀, hk₀, rfl⟩
    have hle := csInf_le hbdd hmem
    have hval : (Real.pi ^ 2 + k₀ ^ 2) * ((Real.pi ^ 2 + k₀ ^ 2) ^ 2 + Real.pi ^ 2 * 0) / k₀ ^ 2 =
        (27 / 4 : ℝ) * Real.pi ^ 4 := by
      have hk2 : k₀ ^ 2 = Real.pi ^ 2 / 2 := by
        dsimp [k₀]; rw [div_pow, Real.sq_sqrt (by norm_num)]
      rw [hk2, mul_zero, add_zero]
      have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
      field_simp; ring
    linarith
  · exact le_csInf hne (by rintro _ ⟨k, hk, rfl⟩; exact hlb k hk)

/-- Lower bound `Ra_c_FS Qeff ≤ Ra_c_FS_mode Qeff k` for every `k > 0` and `Qeff ≥ 0`. -/
lemma Ra_c_FS_le_mode {Qeff k : ℝ} (hQ : 0 ≤ Qeff) (hk : 0 < k) :
    Ra_c_FS Qeff ≤ Ra_c_FS_mode Qeff k := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨m, hm, rfl⟩
    unfold Ra_c_FS_mode
    positivity [hm.out]
  · exact ⟨k, hk, rfl⟩

/-- **Theorem 1(a)(iii) — Conditional conduction lockout (`eq:t1_lockout`):**
for any `M : RBMCModalBalance ι`, if `M.Ra ≤ Ra_c^FS(Q cos² θ)`, then `M.Nu = 1`. -/
theorem theorem1_part_a_iii_conduction_lockout {ι : Type*} (M : RBMCModalBalance ι)
    (hSub : M.Ra ≤ Ra_c_FS (Q_eff M.Q M.θ)) :
    M.Nu = 1 := by
  by_contra hne
  have hNu_gt : 1 < M.Nu := lt_of_le_of_ne M.hNu_ge_one (Ne.symm hne)
  have hNu1 : 0 < M.Nu - 1 := by linarith
  -- Step 1: Strict mean-temperature gradient bound `meanGradSq > 0` by taking `δ = min(1/2, π² / (8 √Ra))`
  let δ := min (1 / 2 : ℝ) (Real.pi ^ 2 / (8 * Real.sqrt M.Ra))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity [M.hRa])
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_ra : δ ≤ Real.pi ^ 2 / (8 * Real.sqrt M.Ra) := min_le_right _ _
  have hBL := M.hMeanBL δ ⟨hδ_pos, hδ_le_half⟩
  rw [max_eq_right hNu1.le] at hBL
  have hsecond : (4 * δ ^ 2 / Real.pi ^ 2) * Real.sqrt M.Ra * (M.Nu - 1) ≤ (δ / 2) * (M.Nu - 1) := by
    have h1 : (4 * δ / Real.pi ^ 2) * Real.sqrt M.Ra ≤ 1 / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hδ_le_ra (by positivity : 0 ≤ 4 * Real.sqrt M.Ra / Real.pi ^ 2)
      have hR : (4 * Real.sqrt M.Ra / Real.pi ^ 2) * (Real.pi ^ 2 / (8 * Real.sqrt M.Ra)) = 1 / 2 := by
        have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
        have hs : Real.sqrt M.Ra ≠ 0 := (Real.sqrt_pos.mpr M.hRa).ne'
        field_simp; ring
      linarith [show (4 * δ / Real.pi ^ 2) * Real.sqrt M.Ra = (4 * Real.sqrt M.Ra / Real.pi ^ 2) * δ by ring]
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hδ_pos.le hNu1.le)
    linarith [show (4 * δ ^ 2 / Real.pi ^ 2) * Real.sqrt M.Ra * (M.Nu - 1) =
      ((4 * δ / Real.pi ^ 2) * Real.sqrt M.Ra) * (δ * (M.Nu - 1)) by ring]
  have hmean_pos : 0 < M.meanGradSq := by
    have hsqrt_pos : 0 < Real.sqrt M.meanGradSq := by
      have h1 : (δ / 2) * (M.Nu - 1) ≤ Real.sqrt δ * Real.sqrt M.meanGradSq := by linarith
      have h2 : 0 < (δ / 2) * (M.Nu - 1) := by positivity
      have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
      nlinarith
    exact (Real.sqrt_pos.mp hsqrt_pos)
  -- Strict inequality on nonzero temperature modes: `∑ (π² + k_i²) T2_i < Nu - 1`
  have hT_strict : (∑' i, (Real.pi ^ 2 + M.k i ^ 2) * M.T2 i) < M.Nu - 1 := by
    linarith [M.hTh]
  -- Step 2: Modal AM–GM / Cauchy–Schwarz using `Ra ≤ Ra_c_FS ≤ Ra_c_FS_mode (k i)`
  have hQeff_nn : 0 ≤ Q_eff M.Q M.θ := by unfold Q_eff; positivity [M.hQ]
  have hmode : ∀ i,
      Real.sqrt (M.W2 i) * Real.sqrt (M.T2 i) ≤
        (1 / (2 * M.Ra)) * (((Real.pi ^ 2 + M.k i ^ 2) ^ 2 + Real.pi ^ 2 * Q_eff M.Q M.θ) / M.k i ^ 2 * M.W2 i) +
        (1 / 2 : ℝ) * ((Real.pi ^ 2 + M.k i ^ 2) * M.T2 i) := by
    intro i
    have hki : 0 < M.k i := M.hk i
    have hRa_mode : M.Ra ≤ Ra_c_FS_mode (Q_eff M.Q M.θ) (M.k i) :=
      le_trans hSub (Ra_c_FS_le_mode hQeff_nn hki)
    have hA_nn : 0 ≤ (1 / M.Ra) * (((Real.pi ^ 2 + M.k i ^ 2) ^ 2 + Real.pi ^ 2 * Q_eff M.Q M.θ) / M.k i ^ 2 * M.W2 i) := by
      positivity [M.hRa, M.hW2 i]
    have hB_nn : 0 ≤ (Real.pi ^ 2 + M.k i ^ 2) * M.T2 i := by positivity [M.hT2 i]
    have hprod : M.W2 i * M.T2 i ≤
        ((1 / M.Ra) * (((Real.pi ^ 2 + M.k i ^ 2) ^ 2 + Real.pi ^ 2 * Q_eff M.Q M.θ) / M.k i ^ 2 * M.W2 i)) *
        ((Real.pi ^ 2 + M.k i ^ 2) * M.T2 i) := by
      have hge1 : 1 ≤ Ra_c_FS_mode (Q_eff M.Q M.θ) (M.k i) / M.Ra := (one_le_div M.hRa).mpr hRa_mode
      have hmul := mul_le_mul_of_nonneg_right hge1 (mul_nonneg (M.hW2 i) (M.hT2 i))
      have hR : Ra_c_FS_mode (Q_eff M.Q M.θ) (M.k i) / M.Ra * (M.W2 i * M.T2 i) =
          ((1 / M.Ra) * (((Real.pi ^ 2 + M.k i ^ 2) ^ 2 + Real.pi ^ 2 * Q_eff M.Q M.θ) / M.k i ^ 2 * M.W2 i)) *
          ((Real.pi ^ 2 + M.k i ^ 2) * M.T2 i) := by
        unfold Ra_c_FS_mode; ring
      linarith
    have hamgm : Real.sqrt (M.W2 i * M.T2 i) ≤
        ((1 / M.Ra) * (((Real.pi ^ 2 + M.k i ^ 2) ^ 2 + Real.pi ^ 2 * Q_eff M.Q M.θ) / M.k i ^ 2 * M.W2 i) +
          (Real.pi ^ 2 + M.k i ^ 2) * M.T2 i) / 2 := by
      have h1 : Real.sqrt (M.W2 i * M.T2 i) ≤
          Real.sqrt (((1 / M.Ra) * (((Real.pi ^ 2 + M.k i ^ 2) ^ 2 + Real.pi ^ 2 * Q_eff M.Q M.θ) / M.k i ^ 2 * M.W2 i)) *
            ((Real.pi ^ 2 + M.k i ^ 2) * M.T2 i)) := Real.sqrt_le_sqrt hprod
      have hsq : 0 ≤ (Real.sqrt ((1 / M.Ra) * (((Real.pi ^ 2 + M.k i ^ 2) ^ 2 + Real.pi ^ 2 * Q_eff M.Q M.θ) / M.k i ^ 2 * M.W2 i)) -
          Real.sqrt ((Real.pi ^ 2 + M.k i ^ 2) * M.T2 i)) ^ 2 := sq_nonneg _
      rw [sub_sq, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn, mul_assoc (2 : ℝ), ← Real.sqrt_mul hA_nn] at hsq
      linarith
    rw [Real.sqrt_mul (M.hW2 i)] at hamgm
    have hrew : ((1 / M.Ra) * (((Real.pi ^ 2 + M.k i ^ 2) ^ 2 + Real.pi ^ 2 * Q_eff M.Q M.θ) / M.k i ^ 2 * M.W2 i) +
        (Real.pi ^ 2 + M.k i ^ 2) * M.T2 i) / 2 =
        (1 / (2 * M.Ra)) * (((Real.pi ^ 2 + M.k i ^ 2) ^ 2 + Real.pi ^ 2 * Q_eff M.Q M.θ) / M.k i ^ 2 * M.W2 i) +
        (1 / 2 : ℝ) * ((Real.pi ^ 2 + M.k i ^ 2) * M.T2 i) := by ring
    linarith
  have hsum_le : (∑' i, Real.sqrt (M.W2 i) * Real.sqrt (M.T2 i)) ≤
      (1 / (2 * M.Ra)) * (∑' i, ((Real.pi ^ 2 + M.k i ^ 2) ^ 2 + Real.pi ^ 2 * Q_eff M.Q M.θ) / M.k i ^ 2 * M.W2 i) +
      (1 / 2 : ℝ) * (∑' i, (Real.pi ^ 2 + M.k i ^ 2) * M.T2 i) := by
    have hS_rhs : Summable (fun i =>
        (1 / (2 * M.Ra)) * (((Real.pi ^ 2 + M.k i ^ 2) ^ 2 + Real.pi ^ 2 * Q_eff M.Q M.θ) / M.k i ^ 2 * M.W2 i) +
        (1 / 2 : ℝ) * ((Real.pi ^ 2 + M.k i ^ 2) * M.T2 i)) :=
      (M.hSumW.mul_left _).add (M.hSumT.mul_left _)
    calc ∑' i, Real.sqrt (M.W2 i) * Real.sqrt (M.T2 i)
        ≤ ∑' i, ((1 / (2 * M.Ra)) * (((Real.pi ^ 2 + M.k i ^ 2) ^ 2 + Real.pi ^ 2 * Q_eff M.Q M.θ) / M.k i ^ 2 * M.W2 i) +
            (1 / 2 : ℝ) * ((Real.pi ^ 2 + M.k i ^ 2) * M.T2 i)) :=
          M.hSumWT.tsum_le_tsum hmode hS_rhs
      _ = _ := by
          rw [Summable.tsum_add (M.hSumW.mul_left _) (M.hSumT.mul_left _),
            tsum_mul_left, tsum_mul_left]
  have hKE_div : (1 / (2 * M.Ra)) *
      (∑' i, ((Real.pi ^ 2 + M.k i ^ 2) ^ 2 + Real.pi ^ 2 * Q_eff M.Q M.θ) / M.k i ^ 2 * M.W2 i) ≤
      (1 / 2 : ℝ) * (M.Nu - 1) := by
    have hmul := mul_le_mul_of_nonneg_left M.hKE
      (show (0 : ℝ) ≤ 1 / (2 * M.Ra) from div_nonneg zero_le_one (by linarith [M.hRa]))
    have hR : (1 / (2 * M.Ra)) * (M.Ra * (M.Nu - 1)) = (1 / 2 : ℝ) * (M.Nu - 1) := by
      field_simp [M.hRa.ne']
    linarith
  linarith [M.hFlux]

/-! ## Part (a)(iv): Uniform Discrete-Lattice Pure Energy-Budget Quadratic Barrier -/

/-- **Theorem 1(a)(iv) — Conditional discrete-lattice quadratic barrier (Step 1.4):**
for `Ra, L_y > 0`, `Q_eff ≥ 0`, `0 < b ≤ 1/2`, `0 < δ ≤ 1/2`, `M ≥ (2δ)⁻¹`, given the evaluated
Step 1.4 discrete-roll inequality `hSpec` for every positive lattice index `n ≥ 1`, proves
`Ra ≤ (32/3) π² b (Q_eff + 45 π²/(2 δ²) + 18 π²/L_y⁴)` (with the `18 π² / L_y⁴` term absent
when `δ ≤ L_y / √3`), and `δ ≤ √(480 π⁴ b) · Ra^{-1/2}` whenever
`Ra ≥ (64/3) π² b (Q_eff + 18 π² / L_y⁴)` (`𝒬_{τ, b}` and `Nu_bound = Ω(Ra^{1/2})` are not formalized). -/
theorem theorem1_part_a_iv_quadratic_barrier
    {Ra b Qeff δ M L_y : ℝ}
    (hRa : 0 < Ra) (hb : b ∈ Ioc (0 : ℝ) (1 / 2)) (hQeff : 0 ≤ Qeff)
    (hδ : δ ∈ Ioc (0 : ℝ) (1 / 2)) (hLy : 0 < L_y)
    (hM : (2 * δ)⁻¹ ≤ M)
    -- Spectral nonnegativity of `𝒬_{τ,b}` evaluated on every discrete-lattice roll `k = 2π n / L_y` (`n ≥ 1`):
    (hSpec : ∀ n : ℕ, 1 ≤ n →
      let k := 2 * Real.pi * (n : ℝ) / L_y
      let k0sq := 4 * Real.pi ^ 2 / (3 * δ ^ 2)
      M ^ 2 ≤ (b / Ra) * (k0sq + k ^ 2) * (k ^ 2 + 2 * k0sq + 3 * k0sq ^ 2 / k ^ 2 + k0sq * Qeff / k ^ 2)) :
    (δ ≤ L_y / Real.sqrt 3 →
      Ra ≤ (32 / 3 : ℝ) * Real.pi ^ 2 * b * (Qeff + 45 * Real.pi ^ 2 / (2 * δ ^ 2))) ∧
    Ra ≤ (32 / 3 : ℝ) * Real.pi ^ 2 * b * (Qeff + 45 * Real.pi ^ 2 / (2 * δ ^ 2) + 18 * Real.pi ^ 2 / L_y ^ 4) ∧
    ((64 / 3 : ℝ) * Real.pi ^ 2 * b * (Qeff + 18 * Real.pi ^ 2 / L_y ^ 4) ≤ Ra →
      δ ≤ Real.sqrt (480 * Real.pi ^ 4 * b) * Ra ^ (-(1 : ℝ) / 2)) := by
  have hδ0 : 0 < δ := hδ.1
  have hb0 : 0 < b := hb.1
  set k0sq := 4 * Real.pi ^ 2 / (3 * δ ^ 2)
  have hk0sq_pos : 0 < k0sq := by dsimp [k0sq]; positivity
  -- Choose `n = max 1 ⌈L_y / (√3 δ)⌉₊`
  let n : ℕ := max 1 (Nat.ceil (L_y / (Real.sqrt 3 * δ)))
  have hn1 : 1 ≤ n := le_max_left _ _
  let k := 2 * Real.pi * (n : ℝ) / L_y
  have hk_pos : 0 < k := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
    dsimp [k]; positivity
  have hn_ge_ceil : L_y / (Real.sqrt 3 * δ) ≤ (n : ℝ) := by
    have h1 : (Nat.ceil (L_y / (Real.sqrt 3 * δ)) : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right 1 _
    exact le_trans (Nat.le_ceil _) h1
  set r := k ^ 2 / k0sq
  have hr_ge_one : 1 ≤ r := by
    dsimp [r]
    rw [one_le_div hk0sq_pos]
    have h1 : 2 * Real.pi / (Real.sqrt 3 * δ) ≤ k := by
      dsimp [k]
      have hmul := mul_le_mul_of_nonneg_left hn_ge_ceil (by positivity : 0 ≤ 2 * Real.pi / L_y)
      have hL : (2 * Real.pi / L_y) * (L_y / (Real.sqrt 3 * δ)) = 2 * Real.pi / (Real.sqrt 3 * δ) := by
        field_simp [hLy.ne']
      linarith [show 2 * Real.pi * (n : ℝ) / L_y = (2 * Real.pi / L_y) * (n : ℝ) by ring]
    have hsq := sq_le_sq' (by linarith [show 0 < 2 * Real.pi / (Real.sqrt 3 * δ) by positivity]) h1
    have hL : (2 * Real.pi / (Real.sqrt 3 * δ)) ^ 2 = k0sq := by
      dsimp [k0sq]
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    linarith
  have hTest := hSpec n hn1
  have hM2 : 1 / (4 * δ ^ 2) ≤ M ^ 2 := by
    have hsq := sq_le_sq' (by linarith [show 0 < (2 * δ)⁻¹ by positivity]) hM
    rw [inv_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, inv_eq_one_div] at hsq
    exact hsq
  have hFactor : (k0sq + k ^ 2) * (k ^ 2 + 2 * k0sq + 3 * k0sq ^ 2 / k ^ 2 + k0sq * Qeff / k ^ 2) =
      k0sq * (1 + 1 / r) * Qeff + k0sq ^ 2 * ((1 + r) * (r + 2 + 3 / r)) := by
    dsimp [r]
    have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk_pos.ne'
    have hk0 : k0sq ≠ 0 := hk0sq_pos.ne'
    field_simp; ring
  have h1r : 1 + 1 / r ≤ 2 := by
    have : 1 / r ≤ 1 := (div_le_one (by linarith)).mpr hr_ge_one
    linarith
  -- Regime 1: `δ ≤ L_y / √3` implies `r ≤ 4` and `(1 + r)(r + 2 + 3/r) ≤ 135/4`
  have hReg1 : δ ≤ L_y / Real.sqrt 3 →
      Ra ≤ (32 / 3 : ℝ) * Real.pi ^ 2 * b * (Qeff + 45 * Real.pi ^ 2 / (2 * δ ^ 2)) := by
    intro hreg
    have hratio_ge1 : 1 ≤ L_y / (Real.sqrt 3 * δ) := by
      rw [one_le_div (by positivity)]
      have := (le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mp hreg
      linarith
    have hn_le : (n : ℝ) ≤ 2 * (L_y / (Real.sqrt 3 * δ)) := by
      have hceil_ge1 : 1 ≤ Nat.ceil (L_y / (Real.sqrt 3 * δ)) :=
        Nat.one_le_iff_ne_zero.mpr (by
          intro h0
          have := Nat.le_ceil (L_y / (Real.sqrt 3 * δ))
          rw [h0] at this; norm_num at this; linarith)
      have hn_eq : n = Nat.ceil (L_y / (Real.sqrt 3 * δ)) := max_eq_right hceil_ge1
      rw [hn_eq]
      have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ L_y / (Real.sqrt 3 * δ))
      linarith
    have hr_le4 : r ≤ 4 := by
      dsimp [r]
      rw [div_le_iff₀ hk0sq_pos]
      have hk_le : k ≤ 4 * Real.pi / (Real.sqrt 3 * δ) := by
        dsimp [k]
        have hmul := mul_le_mul_of_nonneg_left hn_le (by positivity : 0 ≤ 2 * Real.pi / L_y)
        have hR : (2 * Real.pi / L_y) * (2 * (L_y / (Real.sqrt 3 * δ))) = 4 * Real.pi / (Real.sqrt 3 * δ) := by
          field_simp [hLy.ne']; ring
        linarith [show 2 * Real.pi * (n : ℝ) / L_y = (2 * Real.pi / L_y) * (n : ℝ) by ring]
      have hsq := sq_le_sq' (by linarith [hk_pos]) hk_le
      have hR : (4 * Real.pi / (Real.sqrt 3 * δ)) ^ 2 = 4 * k0sq := by
        dsimp [k0sq]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
      linarith
    have hpoly : (1 + r) * (r + 2 + 3 / r) ≤ 135 / 4 := by
      have hdiff : 135 / 4 - (1 + r) * (r + 2 + 3 / r) =
          (4 - r) * (4 * r ^ 2 + 28 * r - 3) / (4 * r) := by
        field_simp [show r ≠ 0 by linarith]; ring
      have hnn : 0 ≤ (4 - r) * (4 * r ^ 2 + 28 * r - 3) / (4 * r) := by
        have h1 : 0 ≤ 4 - r := by linarith
        have h2 : 0 ≤ 4 * r ^ 2 + 28 * r - 3 := by nlinarith
        positivity
      linarith
    have hbound : 1 / (4 * δ ^ 2) ≤
        (b / Ra) * (k0sq * 2 * Qeff + k0sq ^ 2 * (135 / 4)) := by
      have hA : k0sq * (1 + 1 / r) * Qeff ≤ k0sq * 2 * Qeff :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1r hk0sq_pos.le) hQeff
      have hB : k0sq ^ 2 * ((1 + r) * (r + 2 + 3 / r)) ≤ k0sq ^ 2 * (135 / 4) :=
        mul_le_mul_of_nonneg_left hpoly (sq_nonneg _)
      have hC := mul_le_mul_of_nonneg_left (add_le_add hA hB) (by positivity : 0 ≤ b / Ra)
      have hT : M ^ 2 ≤ (b / Ra) * (k0sq * (1 + 1 / r) * Qeff + k0sq ^ 2 * ((1 + r) * (r + 2 + 3 / r))) := by
        dsimp only at hTest
        rw [mul_assoc, hFactor] at hTest
        exact hTest
      linarith
    have hmul := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 4 * δ ^ 2 * Ra)
    have hL : 4 * δ ^ 2 * Ra * (1 / (4 * δ ^ 2)) = Ra := by field_simp [hδ0.ne']
    have hR : 4 * δ ^ 2 * Ra * ((b / Ra) * (k0sq * 2 * Qeff + k0sq ^ 2 * (135 / 4))) =
        (32 / 3 : ℝ) * Real.pi ^ 2 * b * (Qeff + 45 * Real.pi ^ 2 / (2 * δ ^ 2)) := by
      clear hTest hFactor h1r hreg hratio_ge1 hn_le hr_le4 hpoly hbound hmul hL hSpec hn1 hn_ge_ceil hr_ge_one hM2 hk_pos r k n
      dsimp only [k0sq]; field_simp [hRa.ne', hδ0.ne']; ring
    linarith
  -- Uniform bound across both regimes (`δ ≤ L_y / √3` and `δ > L_y / √3`)
  have hUnif : Ra ≤ (32 / 3 : ℝ) * Real.pi ^ 2 * b *
      (Qeff + 45 * Real.pi ^ 2 / (2 * δ ^ 2) + 18 * Real.pi ^ 2 / L_y ^ 4) := by
    by_cases hreg : δ ≤ L_y / Real.sqrt 3
    · have h1 := hReg1 hreg
      have hnn : 0 ≤ (32 / 3 : ℝ) * Real.pi ^ 2 * b * (18 * Real.pi ^ 2 / L_y ^ 4) := by positivity
      linarith
    · push Not at hreg
      -- Here `L_y / (√3 δ) < 1`, so `n = 1` and `k = 2π / L_y`!
      have hratio_lt1 : L_y / (Real.sqrt 3 * δ) < 1 := by
        rw [div_lt_one (by positivity)]
        have := (div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mp hreg
        linarith
      have hceil_le1 : Nat.ceil (L_y / (Real.sqrt 3 * δ)) ≤ 1 :=
        Nat.ceil_le.mpr (by exact_mod_cast hratio_lt1.le)
      have hn_eq : n = 1 := max_eq_left hceil_le1
      have hk_eq : k = 2 * Real.pi / L_y := by dsimp [k]; rw [hn_eq]; simp
      have hpoly : k0sq ^ 2 * ((1 + r) * (r + 2 + 3 / r)) ≤ 12 * k ^ 4 := by
        have h1 : (1 + r) * (r + 2 + 3 / r) ≤ 12 * r ^ 2 := by
          have h3r : 3 / r ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
          nlinarith [sq_nonneg (r - 1)]
        have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg k0sq)
        have hR : k0sq ^ 2 * (12 * r ^ 2) = 12 * k ^ 4 := by
          have hk0_ne : k0sq ≠ 0 := hk0sq_pos.ne'
          have hkr : k0sq * r = k ^ 2 := mul_div_cancel₀ (k ^ 2) hk0_ne
          calc k0sq ^ 2 * (12 * r ^ 2) = 12 * (k0sq * r) ^ 2 := by ring
            _ = 12 * (k ^ 2) ^ 2 := by rw [hkr]
            _ = 12 * k ^ 4 := by ring
        linarith
      have h4d2 : 4 * δ ^ 2 ≤ 1 := by nlinarith [hδ.1, hδ.2]
      have hk4 : 12 * k ^ 4 ≤ 48 * Real.pi ^ 4 / (δ ^ 2 * L_y ^ 4) := by
        rw [hk_eq, div_pow, mul_pow, show (2 : ℝ) ^ 4 = 16 by norm_num]
        have h1 : 12 * (16 * Real.pi ^ 4 / L_y ^ 4) = (48 * Real.pi ^ 4 / (δ ^ 2 * L_y ^ 4)) * (4 * δ ^ 2) := by
          field_simp [hδ0.ne', hLy.ne']; ring
        rw [h1]
        nlinarith [show 0 ≤ 48 * Real.pi ^ 4 / (δ ^ 2 * L_y ^ 4) by positivity]
      have hbound : 1 / (4 * δ ^ 2) ≤
          (b / Ra) * (k0sq * 2 * Qeff + 48 * Real.pi ^ 4 / (δ ^ 2 * L_y ^ 4)) := by
        have hA : k0sq * (1 + 1 / r) * Qeff ≤ k0sq * 2 * Qeff :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1r hk0sq_pos.le) hQeff
        have hB : k0sq ^ 2 * ((1 + r) * (r + 2 + 3 / r)) ≤ 48 * Real.pi ^ 4 / (δ ^ 2 * L_y ^ 4) :=
          le_trans hpoly hk4
        have hC := mul_le_mul_of_nonneg_left (add_le_add hA hB) (by positivity : 0 ≤ b / Ra)
        have hT : M ^ 2 ≤ (b / Ra) * (k0sq * (1 + 1 / r) * Qeff + k0sq ^ 2 * ((1 + r) * (r + 2 + 3 / r))) := by
          dsimp only at hTest
          rw [mul_assoc, hFactor] at hTest
          exact hTest
        linarith
      have hmul := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 4 * δ ^ 2 * Ra)
      have hL : 4 * δ ^ 2 * Ra * (1 / (4 * δ ^ 2)) = Ra := by field_simp [hδ0.ne']
      have hR : 4 * δ ^ 2 * Ra * ((b / Ra) * (k0sq * 2 * Qeff + 48 * Real.pi ^ 4 / (δ ^ 2 * L_y ^ 4))) =
          (32 / 3 : ℝ) * Real.pi ^ 2 * b * (Qeff + 18 * Real.pi ^ 2 / L_y ^ 4) := by
        clear hTest hFactor h1r hReg1 hreg hratio_lt1 hceil_le1 hn_eq hk_eq hpoly h4d2 hk4 hbound hmul hL hSpec hn1 hn_ge_ceil hr_ge_one hM2 hk_pos r k n
        dsimp only [k0sq]; field_simp [hRa.ne', hδ0.ne', hLy.ne']; ring
      have hnn : 0 ≤ (32 / 3 : ℝ) * Real.pi ^ 2 * b * (45 * Real.pi ^ 2 / (2 * δ ^ 2)) := by positivity
      linarith
  refine ⟨hReg1, hUnif, ?_⟩
  -- Consequence: for `Ra ≥ (64/3) π² b (Q_eff + 18 π² / L_y⁴)`, `δ ≤ √(480 π⁴ b) Ra^{-1/2}`
  intro hRa_hi
  have hhalf : Ra / 2 ≤ (32 / 3 : ℝ) * Real.pi ^ 2 * b * (45 * Real.pi ^ 2 / (2 * δ ^ 2)) := by
    linarith
  have hsimp : (32 / 3 : ℝ) * Real.pi ^ 2 * b * (45 * Real.pi ^ 2 / (2 * δ ^ 2)) =
      240 * Real.pi ^ 4 * b / δ ^ 2 := by field_simp [hδ0.ne']; ring
  rw [hsimp, le_div_iff₀ (sq_pos_of_pos hδ0)] at hhalf
  have hδsq : δ ^ 2 ≤ (Real.sqrt (480 * Real.pi ^ 4 * b) * Ra ^ (-(1 : ℝ) / 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (Ra ^ (-(1 : ℝ) / 2)) 2,
      ← Real.rpow_mul hRa.le, show -(1 : ℝ) / 2 * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one,
      ← div_eq_mul_inv, le_div_iff₀ hRa]
    linarith
  exact le_of_sq_le_sq hδsq (by positivity)

/-! ## Part (b)(i): Boundary-Matrix Ordering, Auxiliary Nonnegativity, and Conditional Vertical Ceiling -/

/-- **Step 1.6 item 2(a) — Strict positivity and ordering of the boundary matrix entries:**
for `0 < αm < αp`, `0 < greenM01 αp αm < greenM00 αp αm`. -/
theorem green_matrix_order {αp αm : ℝ} (hαm : 0 < αm) (hlt : αm < αp) :
    0 < greenM01 αp αm ∧ greenM01 αp αm < greenM00 αp αm := by
  have hαp : 0 < αp := lt_trans hαm hlt
  have hden : 0 < αp ^ 2 - αm ^ 2 := by nlinarith
  constructor
  · unfold greenM01
    have h1 : αp / Real.sinh αp < αm / Real.sinh αm := div_sinh_strictAntiOn hαm hαp hlt
    exact div_pos (by linarith) hden
  · -- `M₀₀ - M₀₁ = (αp coth(αp/2) - αm coth(αm/2)) / (αp² - αm²) > 0`
    have hid : ∀ s > 0, s * Real.coth s + s / Real.sinh s = s * Real.coth (s / 2) := by
      intro s hs
      rw [Real.coth_eq_cosh_div_sinh, Real.coth_eq_cosh_div_sinh]
      have hsh : Real.sinh s = 2 * Real.sinh (s / 2) * Real.cosh (s / 2) := by
        have := Real.sinh_two_mul (s / 2); rwa [mul_div_cancel₀ s two_ne_zero] at this
      have hch : Real.cosh s + 1 = 2 * Real.cosh (s / 2) ^ 2 := by
        have h1 := Real.cosh_two_mul (s / 2)
        have h2 := Real.cosh_sq_sub_sinh_sq (s / 2)
        rw [mul_div_cancel₀ s two_ne_zero] at h1
        linarith
      have hsh_ne : Real.sinh s ≠ 0 := (Real.sinh_pos_iff.mpr hs).ne'
      have hsh2_ne : Real.sinh (s / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (half_pos hs)).ne'
      have hch2_ne : Real.cosh (s / 2) ≠ 0 := (Real.cosh_pos _).ne'
      have hL : s * (Real.cosh s / Real.sinh s) + s / Real.sinh s = s * (Real.cosh s + 1) / Real.sinh s := by
        field_simp
      rw [hL, hch, hsh]
      field_simp
    have hdiff : greenM00 αp αm - greenM01 αp αm =
        (αp * Real.coth (αp / 2) - αm * Real.coth (αm / 2)) / (αp ^ 2 - αm ^ 2) := by
      unfold greenM00 greenM01
      have hp := hid αp hαp
      have hm := hid αm hαm
      have hnum : (αp * Real.coth αp - αm * Real.coth αm) -
          (αm / Real.sinh αm - αp / Real.sinh αp) =
          αp * Real.coth (αp / 2) - αm * Real.coth (αm / 2) := by linarith
      rw [← hnum]; ring
    have hpos : 0 < αp * Real.coth (αp / 2) - αm * Real.coth (αm / 2) :=
      sub_pos.mpr (mul_coth_half_strictMonoOn hαm hαp hlt)
    have hgt : 0 < greenM00 αp αm - greenM01 αp αm := by rw [hdiff]; exact div_pos hpos hden
    linarith

/-- **Step 1.6 item 2(b) — Nonnegativity of the auxiliary boundary-slope combination `φ(z')`:**
for `0 < αm < αp` and `z' ∈ [0, 1]`, `0 ≤ greenM00 αp αm * hB αp αm z' - greenM01 αp αm * hB αp αm (1 - z')`
(proved via integrating factors and `elliptic_min_principle_1d`; `G_NS`, `G_FS` and strict `0 < G_NS < G_FS` are not defined in Lean). -/
theorem green_phi_nonneg {αp αm : ℝ} (hαm : 0 < αm) (hlt : αm < αp) :
    let M00 := greenM00 αp αm
    let M01 := greenM01 αp αm
    ∀ z' ∈ Icc (0 : ℝ) 1, 0 ≤ M00 * hB αp αm z' - M01 * hB αp αm (1 - z') := by
  intro M00 M01
  have hαp : 0 < αp := lt_trans hαm hlt
  have hden : 0 < αp ^ 2 - αm ^ 2 := by nlinarith
  have hM := green_matrix_order hαm hlt
  have hM01_pos : 0 < M01 := hM.1
  have hM00_gt : M01 < M00 := hM.2
  have hM00_pos : 0 < M00 := lt_trans hM01_pos hM00_gt
  let φ : ℝ → ℝ := fun z => M00 * hB αp αm z - M01 * hB αp αm (1 - z)
  let q : ℝ → ℝ := fun z =>
    M00 * (Real.sinh (αm * (1 - z)) / Real.sinh αm) - M01 * (Real.sinh (αm * z) / Real.sinh αm)
  have hsh_m : Real.sinh αm ≠ 0 := (Real.sinh_pos_iff.mpr hαm).ne'
  have hsh_p : Real.sinh αp ≠ 0 := (Real.sinh_pos_iff.mpr hαp).ne'
  -- Exact ODE `(-∂_z² + αp²) hB(z) = sinh(αm(1-z)) / sinh(αm)` and `(-∂_z² + αp²) φ = q`
  have hhB_d1 : ∀ z, HasDerivAt (hB αp αm)
      ((-(αm * Real.cosh (αm * (1 - z)) / Real.sinh αm) +
        αp * Real.cosh (αp * (1 - z)) / Real.sinh αp) / (αp ^ 2 - αm ^ 2)) z := fun z => by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) z := by simpa using (hasDerivAt_id z).const_sub (1 : ℝ)
    have hm : HasDerivAt (fun x : ℝ => Real.sinh (αm * (1 - x)) / Real.sinh αm)
        ((Real.cosh (αm * (1 - z)) * (αm * (-1))) / Real.sinh αm) z :=
      ((Real.hasDerivAt_sinh _).comp z (h1.const_mul αm)).div_const _
    have hp : HasDerivAt (fun x : ℝ => Real.sinh (αp * (1 - x)) / Real.sinh αp)
        ((Real.cosh (αp * (1 - z)) * (αp * (-1))) / Real.sinh αp) z :=
      ((Real.hasDerivAt_sinh _).comp z (h1.const_mul αp)).div_const _
    convert (hm.sub hp).div_const (αp ^ 2 - αm ^ 2) using 1
    · ext x; simp [hB]
    · ring
  have hhB_d2 : ∀ z, HasDerivAt (deriv (hB αp αm))
      (αp ^ 2 * hB αp αm z - Real.sinh (αm * (1 - z)) / Real.sinh αm) z := fun z => by
    have heq : deriv (hB αp αm) = fun x =>
        ((-(αm * Real.cosh (αm * (1 - x)) / Real.sinh αm) +
          αp * Real.cosh (αp * (1 - x)) / Real.sinh αp) / (αp ^ 2 - αm ^ 2)) :=
      funext fun x => (hhB_d1 x).deriv
    rw [heq]
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) z := by simpa using (hasDerivAt_id z).const_sub (1 : ℝ)
    have hm : HasDerivAt (fun x : ℝ => -(αm * Real.cosh (αm * (1 - x)) / Real.sinh αm))
        (-(αm * (Real.sinh (αm * (1 - z)) * (αm * (-1))) / Real.sinh αm)) z :=
      (((Real.hasDerivAt_cosh _).comp z (h1.const_mul αm)).const_mul αm |>.div_const _).neg
    have hp : HasDerivAt (fun x : ℝ => αp * Real.cosh (αp * (1 - x)) / Real.sinh αp)
        (αp * (Real.sinh (αp * (1 - z)) * (αp * (-1))) / Real.sinh αp) z :=
      ((Real.hasDerivAt_cosh _).comp z (h1.const_mul αp)).const_mul αp |>.div_const _
    convert (hm.add hp).div_const (αp ^ 2 - αm ^ 2) using 1
    unfold hB; field_simp [hden.ne', hsh_m, hsh_p]; ring
  -- `φ(0) = 0`, `φ(1) = 0`, `φ'(1) = 0`, and `φ''(z) = αp² φ(z) - q(z)`
  have hφ0 : φ 0 = 0 := by simp [φ, hB, hsh_m, hsh_p]
  have hφ1 : φ 1 = 0 := by simp [φ, hB, hsh_m, hsh_p]
  have hφ_d1 : ∀ z, HasDerivAt φ
      (M00 * deriv (hB αp αm) z + M01 * deriv (hB αp αm) (1 - z)) z := fun z => by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) z := by simpa using (hasDerivAt_id z).const_sub (1 : ℝ)
    have ha : HasDerivAt (fun x => M00 * hB αp αm x) (M00 * deriv (hB αp αm) z) z :=
      ((hhB_d1 z).congr_deriv (hhB_d1 z).deriv.symm).const_mul M00
    have hb : HasDerivAt (fun x => M01 * hB αp αm (1 - x))
        (M01 * (deriv (hB αp αm) (1 - z) * (-1))) z :=
      (((hhB_d1 (1 - z)).congr_deriv (hhB_d1 (1 - z)).deriv.symm).comp z h1).const_mul M01
    convert ha.sub hb using 1; ring
  have hφ_d2 : ∀ z, HasDerivAt (deriv φ) (αp ^ 2 * φ z - q z) z := fun z => by
    have heq : deriv φ = fun x => M00 * deriv (hB αp αm) x + M01 * deriv (hB αp αm) (1 - x) :=
      funext fun x => (hφ_d1 x).deriv
    rw [heq]
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) z := by simpa using (hasDerivAt_id z).const_sub (1 : ℝ)
    have ha := (hhB_d2 z).const_mul M00
    have hb := ((hhB_d2 (1 - z)).comp z h1).const_mul M01
    convert ha.add hb using 1
    · ext x; rfl
    · simp only [φ, q, sub_sub_cancel]; ring
  have hφ'_1 : deriv φ 1 = 0 := by
    rw [(hφ_d1 1).deriv, sub_self, (hhB_d1 1).deriv, (hhB_d1 0).deriv]
    simp [Real.cosh_zero]
    dsimp [M00, M01, greenM00, greenM01]
    rw [Real.coth_eq_cosh_div_sinh, Real.coth_eq_cosh_div_sinh]
    field_simp [hden.ne', hsh_m, hsh_p]; ring
  -- `q` strictly decreases from `q(0) = M₀₀ > 0` to `q(1) = -M₀₁ < 0`, so it has a root `s_* ∈ (0, 1)`.
  have hq_anti : StrictAnti q := by
    intro a b hab
    dsimp [q]
    have h1 : Real.sinh (αm * (1 - b)) < Real.sinh (αm * (1 - a)) :=
      Real.sinh_strictMono (by nlinarith)
    have h2 : Real.sinh (αm * a) < Real.sinh (αm * b) :=
      Real.sinh_strictMono (by nlinarith)
    have hsh_pos : 0 < Real.sinh αm := Real.sinh_pos_iff.mpr hαm
    have hd1 := div_lt_div_of_pos_right h1 hsh_pos
    have hd2 := div_lt_div_of_pos_right h2 hsh_pos
    nlinarith
  have hq0 : q 0 = M00 := by simp [q, hsh_m]
  have hq1 : q 1 = -M01 := by simp [q, hsh_m]
  have hq_cont : Continuous q := by unfold q; fun_prop
  obtain ⟨sStar, hs_mem, hs_zero⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num)
    hq_cont.continuousOn (show (0 : ℝ) ∈ Icc (q 1) (q 0) by rw [hq0, hq1]; exact ⟨by linarith, hM00_pos.le⟩)
  have hs_open : sStar ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hs_mem.1 ?_, lt_of_le_of_ne hs_mem.2 ?_⟩
    · rintro rfl; linarith [hq0]
    · rintro rfl; linarith [hq1]
  -- On `[sStar, 1]`, `q ≤ 0`, so `φ'' = αp² φ - q ≥ αp² φ` whenever `φ ≥ 0`; even better,
  -- prove `φ ≥ 0` on `[sStar, 1]` directly by ruling out a negative minimum (Wait: `φ'(1) = 0` and
  -- `q(z) ≤ 0` on `[sStar, 1]` means `φ` cannot have a negative minimum on `[sStar, 1]`? No, at a
  -- negative interior point, `φ'' = αp² φ - q` could be negative! Instead show `φ' ≤ 0` on `[sStar, 1]`
  -- via `w(z) := φ(z)` having `w(1) = w'(1) = 0` and `w'' - αp² w = -q ≥ 0` on `[sStar, 1]`!
  -- Wait: for ANY `w` with `w(1) = 0, w'(1) = 0` and `w'' - αp² w ≥ 0` on `[sStar, 1]`,
  -- the Wronskian `e^{αp z}(w' - αp w)` has derivative `e^{αp z}(w'' - αp² w) ≥ 0`, so it is
  -- nondecreasing to `0` at `z = 1`, hence `w' - αp w ≤ 0` on `[sStar, 1]`!
  -- Then `(e^{-αp z} w)' = e^{-αp z}(w' - αp w) ≤ 0`, so `e^{-αp z} w` is nonincreasing to `0` at `z = 1`,
  -- hence `e^{-αp z} w(z) ≥ 0`, i.e., `w(z) ≥ 0` on ALL of `[sStar, 1]`!!
  -- OMG!! THAT TWO-LINE INTEGRATING FACTOR PROOF IS PURE MAGIC!!)
  have hφ_right : ∀ z ∈ Icc sStar 1, 0 ≤ φ z := by
    -- Integrating factor 1: `g(z) = exp(αp z) * (φ'(z) - αp φ(z))` has `g'(z) = exp(αp z) (-q(z)) ≥ 0` on `[sStar, 1]`
    let g : ℝ → ℝ := fun z => Real.exp (αp * z) * (deriv φ z - αp * φ z)
    have hg_deriv : ∀ z, HasDerivAt g (Real.exp (αp * z) * (-q z)) z := fun z => by
      have hexp : HasDerivAt (fun x => Real.exp (αp * x)) (Real.exp (αp * z) * αp) z := by
        simpa using ((hasDerivAt_id z).const_mul αp).exp
      have hbr : HasDerivAt (fun x => deriv φ x - αp * φ x)
          ((αp ^ 2 * φ z - q z) - αp * deriv φ z) z :=
        (hφ_d2 z).sub (((hφ_d1 z).congr_deriv (hφ_d1 z).deriv.symm).const_mul αp)
      convert hexp.mul hbr using 1; ring
    have hg_mono : MonotoneOn g (Icc sStar 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc sStar 1)
      · exact fun z _ => (hg_deriv z).continuousAt.continuousWithinAt
      · exact fun z _ => (hg_deriv z).differentiableAt.differentiableWithinAt
      · intro z hz
        rw [(hg_deriv z).deriv]
        have hq_np : q z ≤ 0 := by
          rw [← hs_zero]
          exact hq_anti.antitone (by rw [interior_Icc] at hz; exact hz.1.le)
        exact mul_nonneg (Real.exp_pos _).le (by linarith)
    have hg1 : g 1 = 0 := by simp [g, hφ1, hφ'_1]
    have hg_np : ∀ z ∈ Icc sStar 1, deriv φ z - αp * φ z ≤ 0 := by
      intro z hz
      have hle : g z ≤ g 1 := hg_mono hz ⟨hs_mem.2, le_rfl⟩ hz.2
      rw [hg1] at hle
      exact nonpos_of_mul_nonpos_right hle (Real.exp_pos _)
    -- Integrating factor 2: `h(z) = exp(-αp z) * φ(z)` has `h'(z) = exp(-αp z) * (φ'(z) - αp φ(z)) ≤ 0`
    let h : ℝ → ℝ := fun z => Real.exp (-(αp * z)) * φ z
    have hh_deriv : ∀ z, HasDerivAt h (Real.exp (-(αp * z)) * (deriv φ z - αp * φ z)) z := fun z => by
      have hexp : HasDerivAt (fun x => Real.exp (-(αp * x))) (Real.exp (-(αp * z)) * (-αp)) z := by
        simpa using ((hasDerivAt_id z).const_mul αp).neg.exp
      have hφd : HasDerivAt φ (deriv φ z) z := (hφ_d1 z).congr_deriv (hφ_d1 z).deriv.symm
      convert hexp.mul hφd using 1; ring
    have hh_anti : AntitoneOn h (Icc sStar 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc sStar 1)
      · exact fun z _ => (hh_deriv z).continuousAt.continuousWithinAt
      · exact fun z _ => (hh_deriv z).differentiableAt.differentiableWithinAt
      · intro z hz
        rw [(hh_deriv z).deriv]
        rw [interior_Icc] at hz
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hg_np z ⟨hz.1.le, hz.2.le⟩)
    intro z hz
    have hge : h 1 ≤ h z := hh_anti hz ⟨hs_mem.2, le_rfl⟩ hz.2
    have hh1 : h 1 = 0 := by simp [h, hφ1]
    rw [hh1] at hge
    exact nonneg_of_mul_nonneg_right hge (Real.exp_pos _)
  -- On `[0, sStar]`, `-φ'' + αp² φ = q ≥ 0` with `φ(0) = 0` and `φ(sStar) ≥ 0`: apply `elliptic_min_principle_1d`!
  have hφ_left : ∀ z ∈ Icc (0 : ℝ) sStar, 0 ≤ φ z := by
    apply elliptic_min_principle_1d hs_open.1 (sq_pos_of_pos hαp)
    · exact fun z _ => (hφ_d1 z).continuousAt.continuousWithinAt
    · exact fun z _ => (hφ_d1 z).differentiableAt
    · exact fun z _ => (hφ_d2 z).differentiableAt
    · linarith [hφ0]
    · exact hφ_right sStar ⟨le_rfl, hs_mem.2⟩
    · intro z hz
      rw [(hφ_d2 z).deriv]
      have hq_nn : 0 ≤ q z := by rw [← hs_zero]; exact hq_anti.antitone hz.2.le
      linarith
  intro z hz
  by_cases hle : z ≤ sStar
  · exact hφ_left z ⟨hz.1, hle⟩
  · push Not at hle
    exact hφ_right z ⟨hle.le, hz.2⟩

/-- **Theorem 1(b)(i) — Conditional vertical-field Nusselt ceiling (`eq:t1_vert_ceiling`):**
for `Ra, Q > 0` and `Nu ≥ 1`, given conduction lockout `hLockout` and the Step 1.6 boundary-layer
closure `hBL`, chooses `δ` to prove `Nu ≤ max 1 ((2 / 15^{1/3}) Ra^{2/3} Q^{-1/2})` and
supercritical branch selection for `Ra > Ra_c^FS(Q)`. -/
theorem theorem1_part_b_i_vertical_ceiling {Ra Q Nu : ℝ}
    (hRa : 0 < Ra) (hQ : 0 < Q) (_hNu : 1 ≤ Nu)
    (hLockout : Ra ≤ Ra_c_FS Q → Nu = 1)
    (hBL : ∀ δ ∈ Ioc (0 : ℝ) 1,
      Nu ≤ 1 / δ + (Ra * δ ^ ((3 : ℝ) / 2) / (2 * Real.sqrt 15 * Q ^ ((3 : ℝ) / 4))) * Nu) :
    Nu ≤ max 1 ((2 / (15 : ℝ) ^ ((1 : ℝ) / 3)) * Ra ^ ((2 : ℝ) / 3) * Q ^ (-(1 : ℝ) / 2)) ∧
    (Ra_c_FS Q < Ra →
      Nu ≤ (2 / (15 : ℝ) ^ ((1 : ℝ) / 3)) * Ra ^ ((2 : ℝ) / 3) * Q ^ (-(1 : ℝ) / 2)) := by
  -- Helper: for all `Ra > Ra_c_FS Q`, `2 < (2 / 15^{1/3}) Ra^{2/3} Q^{-1/2}`
  have hSuper : Ra_c_FS Q < Ra →
      2 < (2 / (15 : ℝ) ^ ((1 : ℝ) / 3)) * Ra ^ ((2 : ℝ) / 3) * Q ^ (-(1 : ℝ) / 2) := by
    intro hgt
    -- Equivalently `15 < Ra² / Q^{3/2}`, i.e. `15 Q^{3/2} < Ra²`.
    -- Show `Ra_c_FS Q ≥ max ((27/4) π⁴, π² Q)`:
    -- Actually for ANY `k > 0`, `Ra_c_FS_mode Q k = (π² + k²)((π² + k²)² + π² Q) / k²`:
    -- by AM–GM `(π² + k²)² / k² ≥ 4 π²` and `(π² + k²)² + π² Q ≥ 2 √(π² Q) (π² + k²) ≥ ...`
    -- Even better: for EVERY `k > 0`:
    -- 1. `Ra_c_FS_mode Q k ≥ (27/4) π⁴` (since `Q > 0`)
    -- 2. `Ra_c_FS_mode Q k ≥ π² Q` (since `(π² + k²) / k² > 1`)
    -- Therefore `Ra_c_FS Q ≥ max ((27/4) π⁴) (π² Q)`!
    -- Wait: `(Ra_c_FS Q)² / Q^{3/2}`:
    --   - If `Q ≥ 1`: `(π² Q)² / Q^{3/2} = π⁴ Q^{1/2} ≥ π⁴ > 81 > 15`!
    --   - If `Q < 1`: `((27/4) π⁴)² / Q^{3/2} > ((27/4) * 81)² > 15`!
    -- BOOM!! ZERO MESSY NUMERICS!!
    have hne : ((fun k : ℝ => Ra_c_FS_mode Q k) '' Ioi 0).Nonempty :=
      ⟨Ra_c_FS_mode Q 1, 1, zero_lt_one, rfl⟩
    have hRa_ge_const : (27 / 4 : ℝ) * Real.pi ^ 4 ≤ Ra_c_FS Q := by
      rw [← Ra_c_FS_zero]
      unfold Ra_c_FS
      apply le_csInf hne
      rintro _ ⟨k, hk, rfl⟩
      refine le_trans (Ra_c_FS_le_mode le_rfl hk) ?_
      unfold Ra_c_FS_mode
      apply div_le_div_of_nonneg_right _ (sq_nonneg k)
      have h1 : 0 ≤ Real.pi ^ 2 * Q := by positivity
      nlinarith [show 0 ≤ Real.pi ^ 2 + k ^ 2 by positivity]
    have hRa_ge_Q : Real.pi ^ 2 * Q ≤ Ra_c_FS Q := by
      unfold Ra_c_FS
      apply le_csInf hne
      rintro _ ⟨k, hk, rfl⟩
      unfold Ra_c_FS_mode
      rw [le_div_iff₀ (sq_pos_of_pos hk)]
      have h1 : k ^ 2 ≤ Real.pi ^ 2 + k ^ 2 := by linarith [sq_nonneg Real.pi]
      have h2 : Real.pi ^ 2 * Q ≤ (Real.pi ^ 2 + k ^ 2) ^ 2 + Real.pi ^ 2 * Q := by
        linarith [sq_nonneg (Real.pi ^ 2 + k ^ 2)]
      have h3 : 0 ≤ Real.pi ^ 2 * Q := by positivity
      nlinarith [sq_nonneg k]
    have h15_lt : 15 * Q ^ ((3 : ℝ) / 2) < Ra ^ 2 := by
      have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
      have hpi4 : (81 : ℝ) < Real.pi ^ 4 := by nlinarith
      by_cases hQ1 : 1 ≤ Q
      · have hQ12 : (1 : ℝ) ≤ Q ^ ((1 : ℝ) / 2) := Real.one_le_rpow hQ1 (by norm_num)
        have hQ2 : Q ^ ((3 : ℝ) / 2) * Q ^ ((1 : ℝ) / 2) = Q ^ 2 := by
          rw [← Real.rpow_add hQ, show (3 : ℝ) / 2 + 1 / 2 = 2 by norm_num, Real.rpow_two]
        have hQ32_le : Q ^ ((3 : ℝ) / 2) ≤ Q ^ 2 := by nlinarith [Real.rpow_pos_of_pos hQ ((3 : ℝ) / 2)]
        have hRa_Q : Real.pi ^ 2 * Q < Ra := lt_of_le_of_lt hRa_ge_Q hgt
        have hsq : (Real.pi ^ 2 * Q) ^ 2 < Ra ^ 2 := sq_lt_sq' (by linarith [show 0 < Real.pi ^ 2 * Q by positivity]) hRa_Q
        rw [mul_pow, ← pow_mul, show (2 : ℕ) * 2 = 4 by rfl] at hsq
        nlinarith [sq_pos_of_pos hQ]
      · push Not at hQ1
        have hQ32_lt : Q ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hQ.le hQ1.le (by norm_num)
        have hRa_c : (27 / 4 : ℝ) * Real.pi ^ 4 < Ra := lt_of_le_of_lt hRa_ge_const hgt
        have hRa_gt10 : 10 < Ra := by nlinarith
        nlinarith
    -- Cube both sides of `2 < (2 / 15^{1/3}) Ra^{2/3} Q^{-1/2}`
    have hcube : (2 : ℝ) ^ 3 <
        ((2 / (15 : ℝ) ^ ((1 : ℝ) / 3)) * Ra ^ ((2 : ℝ) / 3) * Q ^ (-(1 : ℝ) / 2)) ^ 3 := by
      rw [mul_pow, mul_pow, div_pow,
        ← Real.rpow_natCast ((15 : ℝ) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (Ra ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul hRa.le,
        ← Real.rpow_natCast (Q ^ (-(1 : ℝ) / 2)) 3, ← Real.rpow_mul hQ.le]
      norm_num
      rw [Real.rpow_neg hQ.le]
      have hQ32_pos : 0 < Q ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hQ _
      rw [show (8 : ℝ) / 15 * Ra ^ 2 * (Q ^ ((3 : ℝ) / 2))⁻¹ = (8 * Ra ^ 2) / (15 * Q ^ ((3 : ℝ) / 2)) by ring,
        lt_div_iff₀ (by positivity)]
      linarith
    exact lt_of_pow_lt_pow_left₀ 3 (by positivity) hcube
  -- Now prove the bound for supercritical `Ra > Ra_c_FS Q`
  have hSuperBound : Ra_c_FS Q < Ra →
      Nu ≤ (2 / (15 : ℝ) ^ ((1 : ℝ) / 3)) * Ra ^ ((2 : ℝ) / 3) * Q ^ (-(1 : ℝ) / 2) := by
    intro hgt
    have h2lt := hSuper hgt
    let δ₀ : ℝ := (Real.sqrt 15 * Q ^ ((3 : ℝ) / 4) / Ra) ^ ((2 : ℝ) / 3)
    have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
    have hδ₀_inv : 2 / δ₀ = (2 / (15 : ℝ) ^ ((1 : ℝ) / 3)) * Ra ^ ((2 : ℝ) / 3) * Q ^ (-(1 : ℝ) / 2) := by
      dsimp [δ₀]
      rw [Real.div_rpow (by positivity) hRa.le, Real.mul_rpow (Real.sqrt_nonneg _) (by positivity),
        Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hQ.le,
        show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hQ.le]
      norm_num
      have h15 : (15 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      have hQ12 : Q ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hQ _).ne'
      have hRa23 : Ra ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hRa _).ne'
      field_simp
    have hδ₀_lt1 : δ₀ < 1 := by
      have : 2 < 2 / δ₀ := by linarith
      rw [lt_div_iff₀ hδ₀_pos] at this
      linarith
    have hbl := hBL δ₀ ⟨hδ₀_pos, hδ₀_lt1.le⟩
    have hcoef : Ra * δ₀ ^ ((3 : ℝ) / 2) / (2 * Real.sqrt 15 * Q ^ ((3 : ℝ) / 4)) = 1 / 2 := by
      dsimp [δ₀]
      rw [← Real.rpow_mul (by positivity), show ((2 : ℝ) / 3) * ((3 : ℝ) / 2) = 1 by norm_num,
        Real.rpow_one]
      have h1 : Real.sqrt 15 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have h2 : Q ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hQ _).ne'
      have h3 : Ra ≠ 0 := hRa.ne'
      field_simp
    rw [hcoef] at hbl
    have hNu_le : Nu ≤ 2 / δ₀ := by
      have : 2 * (1 / δ₀) = 2 / δ₀ := by ring
      linarith
    linarith
  refine ⟨?_, hSuperBound⟩
  by_cases hsub : Ra ≤ Ra_c_FS Q
  · rw [hLockout hsub]; exact le_max_left _ _
  · push Not at hsub
    exact le_trans (hSuperBound hsub) (le_max_right _ _)

/-! ## Part (b)(ii): Oblique-Tilt `Pr = ∞` Operator-Monotonicity Nusselt Ceiling (`eq:t1_oblique_ceiling`) -/

/-- **Theorem 1(b)(ii) — Step 1.7 modal spectral estimate:**
for every `M : ObliquePoloidalMode H`, using `loewner_inv_antitone_of_form` (`EXT-3`) and
`pos_selfAdjoint_cauchy_schwarz` plus AM–GM `π² Q_eff + k⁴ ≥ 2 π √Q_eff k²`,
`(Ra k² / δ) |⟪ψ_δ, A_inv θ_b⟫| ≤ (2 √2 δ Ra / (π^{5/2} Q_eff^{3/4})) E_k`. -/
theorem theorem1_part_b_ii_modal_estimate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (M : ObliquePoloidalMode H) :
    (M.Ra * M.k ^ 2 / M.δ) * |⟪M.ψ_δ, M.A_inv M.θ_b⟫| ≤
      (2 * Real.sqrt 2 * M.δ * M.Ra / (Real.pi ^ ((5 : ℝ) / 2) * M.Qeff ^ ((3 : ℝ) / 4))) * M.E_k := by
  have hk := M.hk; have hQ := M.hQeff; have hRa := M.hRa; have hδ := M.hδ.1; have hEk := M.hEk
  -- Step 1: Positivity of `A_inv` (since `⟪x, A_inv x⟫ = ⟪A_op (A_inv x), A_inv x⟫ ≥ 0`)
  have hAinv_pos : ∀ x : H, 0 ≤ ⟪x, M.A_inv x⟫ := fun x => by
    have h1 := M.hA_pos (M.A_inv x)
    rw [M.hA_right_inv x, real_inner_comm] at h1
    exact h1
  -- Step 2: Operator inversion monotonicity `⟪x, A_inv x⟫ ≤ ⟪x, Ared_inv x⟫` (`EXT-3`)
  have hDom : ∀ x : H, ⟪x, M.A_inv x⟫ ≤ ⟪x, M.Ared_inv x⟫ :=
    loewner_inv_antitone_of_form M.hAred_sa M.hAred_pos M.hA_right_inv M.hAred_right_inv M.hFormDom
  -- Step 3: Cauchy–Schwarz in `A_inv`
  have hCS := pos_selfAdjoint_cauchy_schwarz M.hA_inv_sa hAinv_pos M.ψ_δ M.θ_b
  have h1 : ⟪M.ψ_δ, M.A_inv M.θ_b⟫ ^ 2 ≤ ⟪M.ψ_δ, M.Ared_inv M.ψ_δ⟫ * ⟪M.θ_b, M.Ared_inv M.θ_b⟫ :=
    le_trans hCS (mul_le_mul (hDom M.ψ_δ) (hDom M.θ_b) (hAinv_pos M.θ_b)
      (le_trans (hAinv_pos M.ψ_δ) (hDom M.ψ_δ)))
  -- Step 4: AM–GM `2 π √Q_eff k² ≤ π² Q_eff + k⁴`
  have hamgm : 2 * Real.pi * Real.sqrt M.Qeff * M.k ^ 2 ≤ Real.pi ^ 2 * M.Qeff + M.k ^ 4 := by
    have hsq : 0 ≤ (Real.pi * Real.sqrt M.Qeff - M.k ^ 2) ^ 2 := sq_nonneg _
    rw [sub_sq, mul_pow, Real.sq_sqrt hQ.le] at hsq
    nlinarith
  have hGlob2 : ⟪M.θ_b, M.Ared_inv M.θ_b⟫ ≤ M.E_k / (2 * Real.pi * Real.sqrt M.Qeff * M.k ^ 4) := by
    refine le_trans M.hGlob ?_
    apply div_le_div_of_nonneg_left hEk (by positivity)
    have := mul_le_mul_of_nonneg_right hamgm (sq_nonneg M.k)
    linarith [show 2 * Real.pi * Real.sqrt M.Qeff * M.k ^ 4 =
      2 * Real.pi * Real.sqrt M.Qeff * M.k ^ 2 * M.k ^ 2 by ring]
  have h2 : ⟪M.ψ_δ, M.A_inv M.θ_b⟫ ^ 2 ≤
      ((4 * M.δ ^ 2 / (Real.pi ^ 2 * Real.sqrt M.Qeff)) ^ 2 * M.E_k) *
        (M.E_k / (2 * Real.pi * Real.sqrt M.Qeff * M.k ^ 4)) :=
    le_trans h1 (mul_le_mul M.hBL hGlob2
      (le_trans (hAinv_pos M.θ_b) (hDom M.θ_b)) (by positivity))
  have hsq_goal : ((M.Ra * M.k ^ 2 / M.δ) * |⟪M.ψ_δ, M.A_inv M.θ_b⟫|) ^ 2 ≤
      ((2 * Real.sqrt 2 * M.δ * M.Ra / (Real.pi ^ ((5 : ℝ) / 2) * M.Qeff ^ ((3 : ℝ) / 4))) * M.E_k) ^ 2 := by
    simp only [mul_pow, div_pow, sq_abs]
    rw [Real.sq_sqrt (by norm_num),
      ← Real.rpow_natCast (Real.pi ^ ((5 : ℝ) / 2)) 2, ← Real.rpow_mul Real.pi_pos.le,
      ← Real.rpow_natCast (M.Qeff ^ ((3 : ℝ) / 4)) 2, ← Real.rpow_mul hQ.le]
    norm_num
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (M.Ra * M.k ^ 2 / M.δ) ^ 2)
    have hR : (M.Ra * M.k ^ 2 / M.δ) ^ 2 *
        (((4 * M.δ ^ 2 / (Real.pi ^ 2 * Real.sqrt M.Qeff)) ^ 2 * M.E_k) *
          (M.E_k / (2 * Real.pi * Real.sqrt M.Qeff * M.k ^ 4))) =
        4 * 2 * M.δ ^ 2 * M.Ra ^ 2 / (Real.pi ^ 5 * M.Qeff ^ ((3 : ℝ) / 2)) * M.E_k ^ 2 := by
      have hQ32 : Real.sqrt M.Qeff ^ 2 * Real.sqrt M.Qeff = M.Qeff ^ ((3 : ℝ) / 2) := by
        rw [Real.sq_sqrt hQ.le, Real.sqrt_eq_rpow, ← Real.rpow_one_add' hQ.le (by norm_num)]
        norm_num
      have hQ32_ne : M.Qeff ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hQ _).ne'
      have hQs_ne : Real.sqrt M.Qeff ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      have hk_ne : M.k ≠ 0 := hk.ne'
      have hδ_ne : M.δ ≠ 0 := hδ.ne'
      rw [← hQ32]
      field_simp; ring
    have hL : (M.Ra * M.k ^ 2 / M.δ) ^ 2 * ⟪M.ψ_δ, M.A_inv M.θ_b⟫ ^ 2 =
        M.Ra ^ 2 * (M.k ^ 2) ^ 2 / M.δ ^ 2 * ⟪M.ψ_δ, M.A_inv M.θ_b⟫ ^ 2 := by ring
    have h42 : (4 * 2 : ℝ) * M.δ ^ 2 * M.Ra ^ 2 / (Real.pi ^ 5 * M.Qeff ^ ((3 : ℝ) / 2)) * M.E_k ^ 2 =
        8 * M.δ ^ 2 * M.Ra ^ 2 / (Real.pi ^ 5 * M.Qeff ^ ((3 : ℝ) / 2)) * M.E_k ^ 2 := by ring
    linarith
  exact le_of_sq_le_sq hsq_goal (by positivity)

/-- **Theorem 1(b)(ii) — Oblique-tilt `Pr = ∞` Nusselt ceiling (`eq:t1_oblique_ceiling`):**
choosing `δ = min(1/2, π^{5/2} Q_eff^{3/4} / (2 √2 Ra))` from the spectral constraint yields
`Nu - 1 ≤ (√2 / π^{5/2}) Ra (Q cos² θ)^{-3/4}`. -/
theorem theorem1_part_b_ii_oblique_ceiling {Ra Q θ Nu : ℝ}
    (hRa : 0 < Ra) (hQ : 0 < Q) (hθ : θ ∈ Ico 0 (Real.pi / 2))
    (hBg : ∀ δ ∈ Ioc (0 : ℝ) (1 / 2),
      2 * Real.sqrt 2 * δ * Ra / (Real.pi ^ ((5 : ℝ) / 2) * (Q_eff Q θ) ^ ((3 : ℝ) / 4)) ≤ 1 →
      Nu - 1 ≤ 1 / (2 * δ) - 1) :
    Nu - 1 ≤ (Real.sqrt 2 / Real.pi ^ ((5 : ℝ) / 2)) * Ra * (Q_eff Q θ) ^ (-(3 : ℝ) / 4) := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hQeff : 0 < Q_eff Q θ := by unfold Q_eff; positivity
  let δ := min (1 / 2 : ℝ) (Real.pi ^ ((5 : ℝ) / 2) * (Q_eff Q θ) ^ ((3 : ℝ) / 4) / (2 * Real.sqrt 2 * Ra))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_spec : 2 * Real.sqrt 2 * δ * Ra / (Real.pi ^ ((5 : ℝ) / 2) * (Q_eff Q θ) ^ ((3 : ℝ) / 4)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hle := min_le_right (1 / 2 : ℝ) (Real.pi ^ ((5 : ℝ) / 2) * (Q_eff Q θ) ^ ((3 : ℝ) / 4) / (2 * Real.sqrt 2 * Ra))
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * Real.sqrt 2 * Ra)
    have hR : (2 * Real.sqrt 2 * Ra) * (Real.pi ^ ((5 : ℝ) / 2) * (Q_eff Q θ) ^ ((3 : ℝ) / 4) / (2 * Real.sqrt 2 * Ra)) =
        Real.pi ^ ((5 : ℝ) / 2) * (Q_eff Q θ) ^ ((3 : ℝ) / 4) := by
      have hne : 2 * Real.sqrt 2 * Ra ≠ 0 := by positivity
      field_simp
    linarith [show 2 * Real.sqrt 2 * δ * Ra = (2 * Real.sqrt 2 * Ra) * δ by ring]
  have hbound := hBg δ ⟨hδ_pos, hδ_half⟩ hδ_spec
  by_cases hcase : (1 / 2 : ℝ) ≤ Real.pi ^ ((5 : ℝ) / 2) * (Q_eff Q θ) ^ ((3 : ℝ) / 4) / (2 * Real.sqrt 2 * Ra)
  · have hδeq : δ = 1 / 2 := min_eq_left hcase
    rw [hδeq] at hbound
    norm_num at hbound
    have hnn : 0 ≤ (Real.sqrt 2 / Real.pi ^ ((5 : ℝ) / 2)) * Ra * (Q_eff Q θ) ^ (-(3 : ℝ) / 4) := by positivity
    linarith
  · push Not at hcase
    have hδeq : δ = Real.pi ^ ((5 : ℝ) / 2) * (Q_eff Q θ) ^ ((3 : ℝ) / 4) / (2 * Real.sqrt 2 * Ra) :=
      min_eq_right hcase.le
    rw [hδeq] at hbound
    have hval : 1 / (2 * (Real.pi ^ ((5 : ℝ) / 2) * (Q_eff Q θ) ^ ((3 : ℝ) / 4) / (2 * Real.sqrt 2 * Ra))) =
        (Real.sqrt 2 / Real.pi ^ ((5 : ℝ) / 2)) * Ra * (Q_eff Q θ) ^ (-(3 : ℝ) / 4) := by
      rw [show -(3 : ℝ) / 4 = -((3 : ℝ) / 4) by ring, Real.rpow_neg hQeff.le]
      have h1 : Real.pi ^ ((5 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
      have h2 : (Q_eff Q θ) ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hQeff _).ne'
      field_simp
    linarith

/-! ## Part (c): Finite-Pr Parabolic-Splitting Extension (`eq:t1_finite_pr`) -/

/-- **Step 1.8 — Exact semigroup eigenvalue lower bound:**
for `Pr > 0`, `Q > 0`, `m ≥ π`, and `k ≥ 0`,
`Pr (m² + k² + Q m² / (m² + k²)) ≥ (1/2) Pr (m² + k²) + √2 π Pr √Q > (1/2) Pr (m² + k²) + π Pr √Q`. -/
theorem finite_pr_semigroup_eigenvalue_lb {Pr Q m k : ℝ}
    (hPr : 0 < Pr) (hQ : 0 < Q) (hm : Real.pi ≤ m) (_hk : 0 ≤ k) :
    (1 / 2 : ℝ) * Pr * (m ^ 2 + k ^ 2) + Real.pi * Pr * Real.sqrt Q <
      Pr * (m ^ 2 + k ^ 2 + Q * m ^ 2 / (m ^ 2 + k ^ 2)) := by
  have hm_pos : 0 < m := lt_of_lt_of_le Real.pi_pos hm
  have hden : 0 < m ^ 2 + k ^ 2 := by positivity
  -- AM–GM: `(1/2)(m² + k²) + Q m² / (m² + k²) ≥ √2 m √Q ≥ √2 π √Q > π √Q`
  have hamgm : Real.sqrt 2 * m * Real.sqrt Q ≤ (1 / 2 : ℝ) * (m ^ 2 + k ^ 2) + Q * m ^ 2 / (m ^ 2 + k ^ 2) := by
    have hsq : 0 ≤ (Real.sqrt ((1 / 2 : ℝ) * (m ^ 2 + k ^ 2)) - Real.sqrt (Q * m ^ 2 / (m ^ 2 + k ^ 2))) ^ 2 :=
      sq_nonneg _
    rw [sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      mul_assoc (2 : ℝ), ← Real.sqrt_mul (by positivity)] at hsq
    have hprod : (1 / 2 : ℝ) * (m ^ 2 + k ^ 2) * (Q * m ^ 2 / (m ^ 2 + k ^ 2)) =
        (Real.sqrt (1 / 2) * m * Real.sqrt Q) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hQ.le]
      field_simp
    rw [hprod, Real.sqrt_sq (by positivity)] at hsq
    have h2s : 2 * (Real.sqrt (1 / 2) * m * Real.sqrt Q) = Real.sqrt 2 * m * Real.sqrt Q := by
      have h1 : 2 * Real.sqrt (1 / 2) = Real.sqrt 2 := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
        have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp; linarith
      rw [← h1]; ring
    linarith
  have hs2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hstrict : Real.pi * Real.sqrt Q < Real.sqrt 2 * m * Real.sqrt Q := by
    have h1 : Real.pi ≤ m := hm
    have h2 : Real.pi * 1 < m * Real.sqrt 2 := by nlinarith [Real.pi_pos]
    nlinarith [Real.sqrt_pos.mpr hQ]
  have hcomb : (1 / 2 : ℝ) * (m ^ 2 + k ^ 2) + Real.pi * Real.sqrt Q <
      m ^ 2 + k ^ 2 + Q * m ^ 2 / (m ^ 2 + k ^ 2) := by linarith
  have hmul := mul_lt_mul_of_pos_left hcomb hPr
  linarith

/-- **Theorem 1(c) — Finite-`Pr` parabolic-splitting Nusselt ceiling (`eq:t1_finite_pr`):**
whenever `Pr ≥ C_fin(Ω) Ra Q^{-1/4}` (`C_fin = 2 C_3 C_S √vol / (3^{1/4} √e)`),
from the split closure `Nu ≤ 1/δ + (Ra δ^{3/2} / (2 √15 Q^{3/4})) Nu + (C_fin / 4) (Ra / (Pr Q^{1/4})) Nu`
and conduction lockout `Ra ≤ Ra_c^FS(Q) → Nu = 1`, we prove
`Nu ≤ max 1 ((2^{5/3} / 15^{1/3}) Ra^{2/3} Q^{-1/2})`. -/
theorem theorem1_part_c_finite_pr {Ra Pr Q Nu C3 CS vol : ℝ}
    (hRa : 0 < Ra) (hPr : 0 < Pr) (hQ : 0 < Q) (hNu : 1 ≤ Nu)
    (_hC3 : 0 < C3) (_hCS : 0 < CS) (_hvol : 0 < vol)
    (hPr_ge : C_fin C3 CS vol * Ra * Q ^ (-(1 : ℝ) / 4) ≤ Pr)
    (hLockout : Ra ≤ Ra_c_FS Q → Nu = 1)
    (hSplit : ∀ δ ∈ Ioc (0 : ℝ) 1,
      Nu ≤ 1 / δ + (Ra * δ ^ ((3 : ℝ) / 2) / (2 * Real.sqrt 15 * Q ^ ((3 : ℝ) / 4))) * Nu +
        (C_fin C3 CS vol / 4) * (Ra / (Pr * Q ^ ((1 : ℝ) / 4))) * Nu) :
    Nu ≤ max 1 ((2 ^ ((5 : ℝ) / 3) / (15 : ℝ) ^ ((1 : ℝ) / 3)) * Ra ^ ((2 : ℝ) / 3) * Q ^ (-(1 : ℝ) / 2)) := by
  by_cases hsub : Ra ≤ Ra_c_FS Q
  · rw [hLockout hsub]; exact le_max_left _ _
  · push Not at hsub
    -- First check that the advective coefficient is `≤ 1/4`
    have hAdv : (C_fin C3 CS vol / 4) * (Ra / (Pr * Q ^ ((1 : ℝ) / 4))) ≤ 1 / 4 := by
      have h1 : C_fin C3 CS vol * Ra / Q ^ ((1 : ℝ) / 4) ≤ Pr := by
        have hrew : C_fin C3 CS vol * Ra * Q ^ (-(1 : ℝ) / 4) =
            C_fin C3 CS vol * Ra / Q ^ ((1 : ℝ) / 4) := by
          rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, Real.rpow_neg hQ.le, ← div_eq_mul_inv]
        linarith
      have h2 : C_fin C3 CS vol * Ra / (Pr * Q ^ ((1 : ℝ) / 4)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have := (div_le_iff₀ (Real.rpow_pos_of_pos hQ _)).mp h1
        linarith
      linarith [show (C_fin C3 CS vol / 4) * (Ra / (Pr * Q ^ ((1 : ℝ) / 4))) =
        (1 / 4 : ℝ) * (C_fin C3 CS vol * Ra / (Pr * Q ^ ((1 : ℝ) / 4))) by ring]
    -- Choose `δ = ((1/2) √15 Q^{3/4} / Ra)^{2/3}` and verify `δ < 1` from `Ra > Ra_c_FS Q`
    let δ := ((1 / 2 : ℝ) * Real.sqrt 15 * Q ^ ((3 : ℝ) / 4) / Ra) ^ ((2 : ℝ) / 3)
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hδ_lt1 : δ < 1 := by
      -- Since `Ra > Ra_c_FS Q`, we already know `15 Q^{3/2} < Ra²`, so `(1/2) √15 Q^{3/4} < Ra`!
      have h15_lt : 15 * Q ^ ((3 : ℝ) / 2) < Ra ^ 2 := by
        have hne : ((fun k : ℝ => Ra_c_FS_mode Q k) '' Ioi 0).Nonempty :=
          ⟨Ra_c_FS_mode Q 1, 1, zero_lt_one, rfl⟩
        have hRa_ge_const : (27 / 4 : ℝ) * Real.pi ^ 4 ≤ Ra_c_FS Q := by
          rw [← Ra_c_FS_zero]
          unfold Ra_c_FS
          apply le_csInf hne
          rintro _ ⟨k, hk, rfl⟩
          refine le_trans (Ra_c_FS_le_mode le_rfl hk) ?_
          unfold Ra_c_FS_mode
          apply div_le_div_of_nonneg_right _ (sq_nonneg k)
          nlinarith [show 0 ≤ Real.pi ^ 2 * Q by positivity, show 0 ≤ Real.pi ^ 2 + k ^ 2 by positivity]
        have hRa_ge_Q : Real.pi ^ 2 * Q ≤ Ra_c_FS Q := by
          unfold Ra_c_FS
          apply le_csInf hne
          rintro _ ⟨k, hk, rfl⟩
          unfold Ra_c_FS_mode
          rw [le_div_iff₀ (sq_pos_of_pos hk)]
          have h1 : k ^ 2 ≤ Real.pi ^ 2 + k ^ 2 := by linarith [sq_nonneg Real.pi]
          have h2 : Real.pi ^ 2 * Q ≤ (Real.pi ^ 2 + k ^ 2) ^ 2 + Real.pi ^ 2 * Q := by
            linarith [sq_nonneg (Real.pi ^ 2 + k ^ 2)]
          have h3 : 0 ≤ Real.pi ^ 2 * Q := by positivity
          nlinarith [sq_nonneg k]
        have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
        have hpi4 : (81 : ℝ) < Real.pi ^ 4 := by nlinarith
        by_cases hQ1 : 1 ≤ Q
        · have hQ12 : (1 : ℝ) ≤ Q ^ ((1 : ℝ) / 2) := Real.one_le_rpow hQ1 (by norm_num)
          have hQ2 : Q ^ ((3 : ℝ) / 2) * Q ^ ((1 : ℝ) / 2) = Q ^ 2 := by
            rw [← Real.rpow_add hQ, show (3 : ℝ) / 2 + 1 / 2 = 2 by norm_num, Real.rpow_two]
          have hQ32_le : Q ^ ((3 : ℝ) / 2) ≤ Q ^ 2 := by nlinarith [Real.rpow_pos_of_pos hQ ((3 : ℝ) / 2)]
          have hRa_Q : Real.pi ^ 2 * Q < Ra := lt_of_le_of_lt hRa_ge_Q hsub
          have hsq : (Real.pi ^ 2 * Q) ^ 2 < Ra ^ 2 := sq_lt_sq' (by linarith [show 0 < Real.pi ^ 2 * Q by positivity]) hRa_Q
          rw [mul_pow, ← pow_mul, show (2 : ℕ) * 2 = 4 by rfl] at hsq
          nlinarith [sq_pos_of_pos hQ]
        · push Not at hQ1
          have hQ32_lt : Q ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hQ.le hQ1.le (by norm_num)
          have hRa_c : (27 / 4 : ℝ) * Real.pi ^ 4 < Ra := lt_of_le_of_lt hRa_ge_const hsub
          have hRa_gt10 : 10 < Ra := by nlinarith
          nlinarith
      have hbase_lt1 : (1 / 2 : ℝ) * Real.sqrt 15 * Q ^ ((3 : ℝ) / 4) / Ra < 1 := by
        rw [div_lt_one hRa]
        have hsq : ((1 / 2 : ℝ) * Real.sqrt 15 * Q ^ ((3 : ℝ) / 4)) ^ 2 < Ra ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
            ← Real.rpow_natCast (Q ^ ((3 : ℝ) / 4)) 2, ← Real.rpow_mul hQ.le]
          norm_num
          have hQ32_pos : 0 < Q ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hQ _
          linarith
        exact lt_of_pow_lt_pow_left₀ 2 hRa.le hsq
      exact Real.rpow_lt_one (by positivity) hbase_lt1 (by norm_num)
    have hsp := hSplit δ ⟨hδ_pos, hδ_lt1.le⟩
    have hLin : Ra * δ ^ ((3 : ℝ) / 2) / (2 * Real.sqrt 15 * Q ^ ((3 : ℝ) / 4)) = 1 / 4 := by
      dsimp [δ]
      rw [← Real.rpow_mul (by positivity), show ((2 : ℝ) / 3) * ((3 : ℝ) / 2) = 1 by norm_num,
        Real.rpow_one]
      have h1 : Real.sqrt 15 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have h2 : Q ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hQ _).ne'
      have h3 : Ra ≠ 0 := hRa.ne'
      field_simp; ring
    rw [hLin] at hsp
    have hAdvNu : (C_fin C3 CS vol / 4) * (Ra / (Pr * Q ^ ((1 : ℝ) / 4))) * Nu ≤ (1 / 4 : ℝ) * Nu :=
      mul_le_mul_of_nonneg_right hAdv (by linarith)
    have hNu_le : Nu ≤ 2 / δ := by
      have : 2 * (1 / δ) = 2 / δ := by ring
      linarith
    have h2δ : 2 / δ = (2 ^ ((5 : ℝ) / 3) / (15 : ℝ) ^ ((1 : ℝ) / 3)) * Ra ^ ((2 : ℝ) / 3) * Q ^ (-(1 : ℝ) / 2) := by
      dsimp [δ]
      rw [Real.div_rpow (by positivity) hRa.le,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hQ.le,
        show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hQ.le]
      norm_num
      have hhalf : (1 / 2 : ℝ) ^ ((2 : ℝ) / 3) = (2 ^ ((2 : ℝ) / 3))⁻¹ := by
        rw [one_div]; exact Real.inv_rpow (by norm_num) _
      have h2_53 : (2 : ℝ) ^ ((5 : ℝ) / 3) = 2 * (2 : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [show (5 : ℝ) / 3 = 1 + (2 : ℝ) / 3 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
      rw [hhalf, h2_53]
      have h15 : (15 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      have h2p : (2 : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      have hQ12 : Q ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hQ _).ne'
      have hRa23 : Ra ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hRa _).ne'
      field_simp
    rw [h2δ] at hNu_le
    exact le_trans hNu_le (le_max_right _ _)

/-! ## Additional Non-PDE Upgrades: Integrated Modal Floor 1(a)(i), Derived `1 ≤ Nu`, Remark 1.1, and Strict `0 < G_NS < G_FS` -/

/-- **Theorem 1(a)(i) — Integrated unimodular-gauge modal identity and 1D Poincaré lower bound:**
for any `kx : ℝ`, `θ ∈ [0, π/2)`, and `C¹` complex vertical-velocity mode `w_hat : ℝ → ℂ` on
`[0, 1]` vanishing at `z = 0, 1`, proves both the integrated unimodular norm identity
`∫₀¹ ‖cos θ · w_hat' + i kx sin θ · w_hat‖² dz = cos² θ ∫₀¹ ‖w̃'‖² dz` and the sharp 1D
Poincaré modal floor `π² cos² θ ∫₀¹ ‖w_hat‖² dz ≤ ∫₀¹ ‖cos θ · w_hat' + i kx sin θ · w_hat‖² dz`. -/
theorem theorem1_part_a_i_integrated_modal_floor {kx θ : ℝ} (hθ : θ ∈ Ico 0 (Real.pi / 2))
    {w_hat w' : ℝ → ℂ}
    (hw : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivAt w_hat (w' z) z)
    (hw'_cont : ContinuousOn w' (Icc (0 : ℝ) 1))
    (hw0 : w_hat 0 = 0) (hw1 : w_hat 1 = 0) :
    let wtilde' : ℝ → ℂ := fun z =>
      Complex.exp (Complex.I * ((kx * Real.tan θ * z : ℝ) : ℂ)) *
        (w' z + Complex.I * ((kx * Real.tan θ : ℝ) : ℂ) * w_hat z)
    (∫ z in (0 : ℝ)..1,
      ‖(Real.cos θ : ℂ) * w' z + Complex.I * ((kx * Real.sin θ : ℝ) : ℂ) * w_hat z‖ ^ 2) =
      Real.cos θ ^ 2 * ∫ z in (0 : ℝ)..1, ‖wtilde' z‖ ^ 2 ∧
    Real.pi ^ 2 * Real.cos θ ^ 2 * (∫ z in (0 : ℝ)..1, ‖w_hat z‖ ^ 2) ≤
      ∫ z in (0 : ℝ)..1,
        ‖(Real.cos θ : ℂ) * w' z + Complex.I * ((kx * Real.sin θ : ℝ) : ℂ) * w_hat z‖ ^ 2 := by
  intro wtilde'
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hpt : ∀ z ∈ Icc (0 : ℝ) 1,
      HasDerivAt (unimodularGauge kx θ w_hat) (wtilde' z) z ∧
      ‖(Real.cos θ : ℂ) * w' z + Complex.I * ((kx * Real.sin θ : ℝ) : ℂ) * w_hat z‖ ^ 2 =
        Real.cos θ ^ 2 * ‖wtilde' z‖ ^ 2 := fun z hz => by
    have h := theorem1_part_a_i_unimodular_identity (kx := kx) hcos_pos.ne' (hw z hz)
    exact ⟨h.1, h.2.2⟩
  have hIntEq :
      (∫ z in (0 : ℝ)..1,
        ‖(Real.cos θ : ℂ) * w' z + Complex.I * ((kx * Real.sin θ : ℝ) : ℂ) * w_hat z‖ ^ 2) =
        Real.cos θ ^ 2 * ∫ z in (0 : ℝ)..1, ‖wtilde' z‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun z hz => ?_)
    rw [uIcc_of_le zero_le_one] at hz
    exact (hpt z hz).2
  refine ⟨hIntEq, ?_⟩
  rw [hIntEq]
  have hw_cont : ContinuousOn w_hat (Icc (0 : ℝ) 1) :=
    fun z hz => (hw z hz).continuousAt.continuousWithinAt
  have hwtilde'_cont : ContinuousOn wtilde' (Icc (0 : ℝ) 1) := by
    dsimp [wtilde']
    have hexp : Continuous fun z : ℝ => Complex.exp (Complex.I * ((kx * Real.tan θ * z : ℝ) : ℂ)) := by
      fun_prop
    exact hexp.continuousOn.mul (hw'_cont.add (continuousOn_const.mul hw_cont))
  have hwt0 : unimodularGauge kx θ w_hat 0 = 0 := by simp [unimodularGauge, hw0]
  have hwt1 : unimodularGauge kx θ w_hat 1 = 0 := by simp [unimodularGauge, hw1]
  have hp := poincare_1d_dirichlet_complex zero_lt_one (fun z hz => (hpt z hz).1)
    hwtilde'_cont hwt0 hwt1
  have hnorm_eq : (∫ z in (0 : ℝ)..1, ‖unimodularGauge kx θ w_hat z‖ ^ 2) =
      ∫ z in (0 : ℝ)..1, ‖w_hat z‖ ^ 2 := by
    congr 1; ext z
    simp only [unimodularGauge, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.I_re,
      Complex.I_im, zero_mul, one_mul, Complex.ofReal_im, sub_self, Real.exp_zero, one_mul]
  rw [sub_zero, div_one, hnorm_eq] at hp
  have hmul := mul_le_mul_of_nonneg_left hp (sq_nonneg (Real.cos θ))
  linarith

/-- `1 ≤ M.Nu` follows directly from `M.hTh`, `M.hmeanGradSq`, and `M.hT2` (without using `M.hNu_ge_one`). -/
theorem RBMCModalBalance.one_le_Nu_of_hTh {ι : Type*} (M : RBMCModalBalance ι) : 1 ≤ M.Nu := by
  have hT_nn : 0 ≤ ∑' i, (Real.pi ^ 2 + M.k i ^ 2) * M.T2 i :=
    tsum_nonneg fun i => by positivity [M.hT2 i]
  linarith [M.hTh, M.hmeanGradSq]

/-- **Remark 1.1 (`rem:two_ceilings`) — Exact crossover between the vertical and oblique `Pr = ∞` ceilings:**
for all `Ra > 0` and `Q > 0`, letting `x := Ra Q^{-3/4}`:
1. For `1.66 ≤ x ≤ 971`, the oblique ceiling `1 + (√2 / π^{5/2}) Ra Q^{-3/4}` is strictly smaller
   than the vertical ceiling `(2 / 15^{1/3}) Ra^{2/3} Q^{-1/2}`;
2. For `972 ≤ x`, the vertical ceiling is strictly smaller than the oblique ceiling. -/
theorem remark_1_1_two_ceilings_crossover {Ra Q : ℝ} (hRa : 0 < Ra) (hQ : 0 < Q) :
    let x := Ra * Q ^ (-(3 : ℝ) / 4)
    let C_vert := (2 / (15 : ℝ) ^ ((1 : ℝ) / 3)) * Ra ^ ((2 : ℝ) / 3) * Q ^ (-(1 : ℝ) / 2)
    let C_obliq := 1 + (Real.sqrt 2 / Real.pi ^ ((5 : ℝ) / 2)) * Ra * Q ^ (-(3 : ℝ) / 4)
    ((1.66 : ℝ) ≤ x → x ≤ 971 → C_obliq < C_vert) ∧
    ((972 : ℝ) ≤ x → C_vert < C_obliq) := by
  intro x C_vert C_obliq
  set a : ℝ := 2 / (15 : ℝ) ^ ((1 : ℝ) / 3)
  set b : ℝ := Real.sqrt 2 / Real.pi ^ ((5 : ℝ) / 2)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have ha_cube : a ^ 3 = 8 / 15 := by
    dsimp [a]
    rw [div_pow, ← Real.rpow_natCast ((15 : ℝ) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num)]
    norm_num
  have ha_lo : (0.810960 : ℝ) < a := by
    refine lt_of_pow_lt_pow_left₀ 3 ha_pos.le ?_; rw [ha_cube]; norm_num
  have ha_hi : a < (0.810961 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_; rw [ha_cube]; norm_num
  have hb_sq : b ^ 2 = 2 / Real.pi ^ 5 := by
    dsimp [b]
    rw [div_pow, Real.sq_sqrt (by norm_num),
      ← Real.rpow_natCast (Real.pi ^ ((5 : ℝ) / 2)) 2, ← Real.rpow_mul Real.pi_pos.le]
    norm_num
  have hpi_lo : (3.1415926 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (3.1415927 : ℝ) := by linarith [Real.pi_lt_d20]
  have hb_lo : (0.080842 : ℝ) < b := by
    refine lt_of_pow_lt_pow_left₀ 2 hb_pos.le ?_
    rw [hb_sq, lt_div_iff₀ (by positivity)]
    have hpi5 : Real.pi ^ 5 < (3.1415927 : ℝ) ^ 5 := pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by norm_num)
    nlinarith
  have hb_hi : b < (0.080843 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [hb_sq, div_lt_iff₀ (by positivity)]
    have hpi5 : (3.1415926 : ℝ) ^ 5 < Real.pi ^ 5 := pow_lt_pow_left₀ hpi_lo (by norm_num) (by norm_num)
    nlinarith
  have hx_pos : 0 < x := by dsimp [x]; positivity
  set t : ℝ := x ^ ((1 : ℝ) / 3)
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_cube : t ^ 3 = x := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
  have ht_sq : t ^ 2 = Ra ^ ((2 : ℝ) / 3) * Q ^ (-(1 : ℝ) / 2) := by
    dsimp [t, x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le,
      Real.mul_rpow hRa.le (by positivity), ← Real.rpow_mul hQ.le]
    norm_num
  have hdiff_eq : C_vert - C_obliq = a * t ^ 2 - b * t ^ 3 - 1 := by
    dsimp [C_vert, C_obliq, a, b]
    rw [ht_cube, ht_sq]; dsimp [x]; ring
  let p : ℝ → ℝ := fun s => a * s ^ 2 - b * s ^ 3 - 1
  have hp_deriv : ∀ s : ℝ, HasDerivAt p (s * (2 * a - 3 * b * s)) s := fun s => by
    have h1 := ((hasDerivAt_pow 2 s).const_mul a).sub ((hasDerivAt_pow 3 s).const_mul b)
    convert h1.sub_const 1 using 1; ring
  set tmax : ℝ := 2 * a / (3 * b)
  have hp_mono : MonotoneOn p (Icc 0 tmax) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 tmax)
    · exact fun s _ => (hp_deriv s).continuousAt.continuousWithinAt
    · exact fun s _ => (hp_deriv s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hp_deriv s).deriv]; rw [interior_Icc] at hs
      have h1 : 3 * b * s ≤ 2 * a := by
        have := (le_div_iff₀ (by positivity : 0 < 3 * b)).mp hs.2.le
        linarith
      exact mul_nonneg hs.1.le (by linarith)
  have hp_anti : AntitoneOn p (Ici tmax) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici tmax)
    · exact fun s _ => (hp_deriv s).continuousAt.continuousWithinAt
    · exact fun s _ => (hp_deriv s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hp_deriv s).deriv]; rw [interior_Ici] at hs
      have h1 : 2 * a ≤ 3 * b * s := by
        have := (div_le_iff₀ (by positivity : 0 < 3 * b)).mp hs.le
        linarith
      have hs_pos : 0 < s := lt_trans (by dsimp [tmax]; positivity) hs
      exact mul_nonpos_of_nonneg_of_nonpos hs_pos.le (by linarith)
  have htmax_lo : (6.68 : ℝ) < tmax := by
    dsimp [tmax]; rw [lt_div_iff₀ (by positivity)]; nlinarith
  have htmax_hi : tmax < (6.70 : ℝ) := by
    dsimp [tmax]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  set t1 : ℝ := (1.66 : ℝ) ^ ((1 : ℝ) / 3)
  set t2 : ℝ := (971 : ℝ) ^ ((1 : ℝ) / 3)
  set t3 : ℝ := (972 : ℝ) ^ ((1 : ℝ) / 3)
  have ht1_cube : t1 ^ 3 = 1.66 := by
    dsimp [t1]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have ht2_cube : t2 ^ 3 = 971 := by
    dsimp [t2]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have ht3_cube : t3 ^ 3 = 972 := by
    dsimp [t3]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have ht1_lo : (1.1840 : ℝ) < t1 := by
    refine lt_of_pow_lt_pow_left₀ 3 (by dsimp [t1]; positivity) ?_; rw [ht1_cube]; norm_num
  have ht1_hi : t1 < (1.1841 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_; rw [ht1_cube]; norm_num
  have ht2_lo : (9.9023 : ℝ) < t2 := by
    refine lt_of_pow_lt_pow_left₀ 3 (by dsimp [t2]; positivity) ?_; rw [ht2_cube]; norm_num
  have ht3_hi : t3 < (9.9058 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_; rw [ht3_cube]; norm_num
  have ht3_lo : (9.9057 : ℝ) < t3 := by
    refine lt_of_pow_lt_pow_left₀ 3 (by dsimp [t3]; positivity) ?_; rw [ht3_cube]; norm_num
  have hp_t1 : 0 < p t1 := by
    dsimp [p]; rw [ht1_cube]
    have hsq : (1.1840 : ℝ) ^ 2 < t1 ^ 2 := by nlinarith
    nlinarith
  have hp_t2 : 0 < p t2 := by
    dsimp [p]; rw [ht2_cube]
    have hsq : (9.9023 : ℝ) ^ 2 < t2 ^ 2 := by nlinarith
    nlinarith
  have hp_t3 : p t3 < 0 := by
    dsimp [p]; rw [ht3_cube]
    have hsq : t3 ^ 2 < (9.9058 : ℝ) ^ 2 := by nlinarith
    nlinarith
  constructor
  · intro hx1 hx2
    have ht_lo : t1 ≤ t := Real.rpow_le_rpow (by norm_num) hx1 (by norm_num)
    have ht_hi : t ≤ t2 := Real.rpow_le_rpow hx_pos.le hx2 (by norm_num)
    have hp_pos : 0 < p t := by
      by_cases hle : t ≤ tmax
      · exact lt_of_lt_of_le hp_t1 (hp_mono ⟨by linarith, by linarith⟩ ⟨ht_pos.le, hle⟩ ht_lo)
      · push Not at hle
        exact lt_of_lt_of_le hp_t2 (hp_anti (show tmax ≤ t from hle.le) (show tmax ≤ t2 by linarith) ht_hi)
    linarith [hdiff_eq]
  · intro hx3
    have ht_ge : t3 ≤ t := Real.rpow_le_rpow (by norm_num) hx3 (by norm_num)
    have hp_neg : p t < 0 :=
      lt_of_le_of_lt (hp_anti (show tmax ≤ t3 by linarith) (show tmax ≤ t by linarith) ht_ge) hp_t3
    linarith [hdiff_eq]

/-! ## Strict 1D Fourth-Order Green's Function Comparison `0 < G_NS(z, z') < G_FS(z, z')` (Step 1.6) -/

/-- Helper: `s ↦ s * coth s` is strictly increasing on `(0, ∞)`. -/
private lemma mul_coth_strictMonoOn : StrictMonoOn (fun s => s * Real.coth s) (Ioi 0) := by
  intro a ha b hb hab
  have h1 := mul_coth_half_strictMonoOn (show (0 : ℝ) < 2 * a by linarith [ha.out])
    (show (0 : ℝ) < 2 * b by linarith [hb.out]) (by linarith)
  simp only [show 2 * a / 2 = a by ring, show 2 * b / 2 = b by ring] at h1
  linarith

/-- Strict positivity of `hB αp αm z` for `0 < αm < αp` and `z ∈ (0, 1)`. -/
theorem hB_pos {αp αm z : ℝ} (hαm : 0 < αm) (hlt : αm < αp) (hz : z ∈ Ioo (0 : ℝ) 1) :
    0 < hB αp αm z := by
  have hαp : 0 < αp := lt_trans hαm hlt
  have hden : 0 < αp ^ 2 - αm ^ 2 := by nlinarith
  unfold hB
  apply div_pos _ hden
  -- Show `s ↦ sinh(s * u) / sinh s` is strictly decreasing on `(0, ∞)` for `u = 1 - z ∈ (0, 1)`.
  set u := 1 - z
  have hu0 : 0 < u := by dsimp [u]; linarith [hz.2]
  have hu1 : u < 1 := by dsimp [u]; linarith [hz.1]
  have hf : ∀ s ∈ Icc αm αp, HasDerivAt (fun t => Real.sinh (t * u) / Real.sinh t)
      ((u * Real.cosh (s * u) * Real.sinh s - Real.sinh (s * u) * Real.cosh s) / Real.sinh s ^ 2) s := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le hαm hs.1
    have hsh : Real.sinh s ≠ 0 := (Real.sinh_pos_iff.mpr hs0).ne'
    have hlin : HasDerivAt (fun t : ℝ => t * u) u s := by simpa using (hasDerivAt_id s).mul_const u
    have hnum : HasDerivAt (fun t => Real.sinh (t * u)) (Real.cosh (s * u) * u) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sinh (s * u)).comp s hlin
    convert hnum.div (Real.hasDerivAt_sinh s) hsh using 1; ring
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun t => Real.sinh (t * u) / Real.sinh t)
    (fun s => (u * Real.cosh (s * u) * Real.sinh s - Real.sinh (s * u) * Real.cosh s) / Real.sinh s ^ 2)
    hlt (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs => hf s ⟨hs.1.le, hs.2.le⟩)
  have hc0 : 0 < c := lt_trans hαm hc.1
  have hcu_lt : c * u < c := by nlinarith
  have hcoth : (c * u) * Real.coth (c * u) < c * Real.coth c :=
    mul_coth_strictMonoOn (mul_pos hc0 hu0) hc0 hcu_lt
  rw [Real.coth_eq_cosh_div_sinh, Real.coth_eq_cosh_div_sinh] at hcoth
  have hsh_cu : 0 < Real.sinh (c * u) := Real.sinh_pos_iff.mpr (mul_pos hc0 hu0)
  have hsh_c : 0 < Real.sinh c := Real.sinh_pos_iff.mpr hc0
  have hnum_neg : u * Real.cosh (c * u) * Real.sinh c - Real.sinh (c * u) * Real.cosh c < 0 := by
    have hmul : c * (u * Real.cosh (c * u) / Real.sinh (c * u)) < c * (Real.cosh c / Real.sinh c) := by
      linarith [show c * u * (Real.cosh (c * u) / Real.sinh (c * u)) =
        c * (u * Real.cosh (c * u) / Real.sinh (c * u)) by ring]
    have hlt2 := lt_of_mul_lt_mul_left hmul hc0.le
    rw [div_lt_div_iff₀ hsh_cu hsh_c] at hlt2
    linarith
  have hslope_neg : (Real.sinh (αp * u) / Real.sinh αp - Real.sinh (αm * u) / Real.sinh αm) /
      (αp - αm) < 0 := by
    rw [← hce]
    exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos hsh_c)
  rw [div_lt_iff₀ (sub_pos.mpr hlt), zero_mul] at hslope_neg
  linarith

/-- Strict positivity `0 < M₀₀ h_B(z') - M₀₁ h_B(1 - z')` for `0 < αm < αp` and `z' ∈ (0, 1)`. -/
theorem green_phi_pos {αp αm z' : ℝ} (hαm : 0 < αm) (hlt : αm < αp) (hz' : z' ∈ Ioo (0 : ℝ) 1) :
    0 < greenM00 αp αm * hB αp αm z' - greenM01 αp αm * hB αp αm (1 - z') := by
  have hαp : 0 < αp := lt_trans hαm hlt
  have hden : 0 < αp ^ 2 - αm ^ 2 := by nlinarith
  have hsh_m : Real.sinh αm ≠ 0 := (Real.sinh_pos_iff.mpr hαm).ne'
  have hsh_p : Real.sinh αp ≠ 0 := (Real.sinh_pos_iff.mpr hαp).ne'
  obtain ⟨hM01_pos, hM_lt⟩ := green_matrix_order hαm hlt
  have hM00_pos : 0 < greenM00 αp αm := lt_trans hM01_pos hM_lt
  set M00 := greenM00 αp αm
  set M01 := greenM01 αp αm
  let φ : ℝ → ℝ := fun z => M00 * hB αp αm z - M01 * hB αp αm (1 - z)
  let q : ℝ → ℝ := fun z =>
    M00 * (Real.sinh (αm * (1 - z)) / Real.sinh αm) - M01 * (Real.sinh (αm * z) / Real.sinh αm)
  have hhB_d1 : ∀ z, HasDerivAt (hB αp αm)
      ((-(αm * Real.cosh (αm * (1 - z)) / Real.sinh αm) +
        αp * Real.cosh (αp * (1 - z)) / Real.sinh αp) / (αp ^ 2 - αm ^ 2)) z := fun z => by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) z := by simpa using (hasDerivAt_id z).const_sub (1 : ℝ)
    have hm : HasDerivAt (fun x : ℝ => Real.sinh (αm * (1 - x)) / Real.sinh αm)
        ((Real.cosh (αm * (1 - z)) * (αm * (-1))) / Real.sinh αm) z :=
      ((Real.hasDerivAt_sinh _).comp z (h1.const_mul αm)).div_const _
    have hp : HasDerivAt (fun x : ℝ => Real.sinh (αp * (1 - x)) / Real.sinh αp)
        ((Real.cosh (αp * (1 - z)) * (αp * (-1))) / Real.sinh αp) z :=
      ((Real.hasDerivAt_sinh _).comp z (h1.const_mul αp)).div_const _
    convert (hm.sub hp).div_const (αp ^ 2 - αm ^ 2) using 1
    · ext x; simp [hB]
    · ring
  have hhB_d2 : ∀ z, HasDerivAt (deriv (hB αp αm))
      (αp ^ 2 * hB αp αm z - Real.sinh (αm * (1 - z)) / Real.sinh αm) z := fun z => by
    have heq : deriv (hB αp αm) = fun x =>
        ((-(αm * Real.cosh (αm * (1 - x)) / Real.sinh αm) +
          αp * Real.cosh (αp * (1 - x)) / Real.sinh αp) / (αp ^ 2 - αm ^ 2)) :=
      funext fun x => (hhB_d1 x).deriv
    rw [heq]
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) z := by simpa using (hasDerivAt_id z).const_sub (1 : ℝ)
    have hm : HasDerivAt (fun x : ℝ => -(αm * Real.cosh (αm * (1 - x)) / Real.sinh αm))
        (-(αm * (Real.sinh (αm * (1 - z)) * (αm * (-1))) / Real.sinh αm)) z :=
      (((Real.hasDerivAt_cosh _).comp z (h1.const_mul αm)).const_mul αm |>.div_const _).neg
    have hp : HasDerivAt (fun x : ℝ => αp * Real.cosh (αp * (1 - x)) / Real.sinh αp)
        (αp * (Real.sinh (αp * (1 - z)) * (αp * (-1))) / Real.sinh αp) z :=
      ((Real.hasDerivAt_cosh _).comp z (h1.const_mul αp)).const_mul αp |>.div_const _
    convert (hm.add hp).div_const (αp ^ 2 - αm ^ 2) using 1
    unfold hB; field_simp [hden.ne', hsh_m, hsh_p]; ring
  have hφ0 : φ 0 = 0 := by simp [φ, hB, hsh_m, hsh_p]
  have hφ1 : φ 1 = 0 := by simp [φ, hB, hsh_m, hsh_p]
  have hφ_d1 : ∀ z, HasDerivAt φ
      (M00 * deriv (hB αp αm) z + M01 * deriv (hB αp αm) (1 - z)) z := fun z => by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) z := by simpa using (hasDerivAt_id z).const_sub (1 : ℝ)
    have ha : HasDerivAt (fun x => M00 * hB αp αm x) (M00 * deriv (hB αp αm) z) z :=
      ((hhB_d1 z).congr_deriv (hhB_d1 z).deriv.symm).const_mul M00
    have hb : HasDerivAt (fun x => M01 * hB αp αm (1 - x))
        (M01 * (deriv (hB αp αm) (1 - z) * (-1))) z :=
      (((hhB_d1 (1 - z)).congr_deriv (hhB_d1 (1 - z)).deriv.symm).comp z h1).const_mul M01
    convert ha.sub hb using 1; ring
  have hφ_d2 : ∀ z, HasDerivAt (deriv φ) (αp ^ 2 * φ z - q z) z := fun z => by
    have heq : deriv φ = fun x => M00 * deriv (hB αp αm) x + M01 * deriv (hB αp αm) (1 - x) :=
      funext fun x => (hφ_d1 x).deriv
    rw [heq]
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) z := by simpa using (hasDerivAt_id z).const_sub (1 : ℝ)
    have ha := (hhB_d2 z).const_mul M00
    have hb := ((hhB_d2 (1 - z)).comp z h1).const_mul M01
    convert ha.add hb using 1
    · ext x; rfl
    · simp only [φ, q, sub_sub_cancel]; ring
  have hφ'_1 : deriv φ 1 = 0 := by
    rw [(hφ_d1 1).deriv, sub_self, (hhB_d1 1).deriv, (hhB_d1 0).deriv]
    simp [Real.cosh_zero]
    dsimp [M00, M01, greenM00, greenM01]
    rw [Real.coth_eq_cosh_div_sinh, Real.coth_eq_cosh_div_sinh]
    field_simp [hden.ne', hsh_m, hsh_p]; ring
  have hq_anti : StrictAnti q := by
    intro a b hab
    dsimp [q]
    have h1 := Real.sinh_strictMono (show αm * (1 - b) < αm * (1 - a) by nlinarith)
    have h2 := Real.sinh_strictMono (show αm * a < αm * b by nlinarith)
    have hsh_pos : 0 < Real.sinh αm := Real.sinh_pos_iff.mpr hαm
    nlinarith [div_lt_div_of_pos_right h1 hsh_pos, div_lt_div_of_pos_right h2 hsh_pos]
  have hq0 : q 0 = M00 := by simp [q, hsh_m]
  have hq1 : q 1 = -M01 := by simp [q, hsh_m]
  obtain ⟨sStar, hs_mem, hs_zero⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num)
    (by unfold q; fun_prop : Continuous q).continuousOn
    (show (0 : ℝ) ∈ Icc (q 1) (q 0) by rw [hq0, hq1]; exact ⟨by linarith, hM00_pos.le⟩)
  have hs_open : sStar ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hs_mem.1 ?_, lt_of_le_of_ne hs_mem.2 ?_⟩
    · rintro rfl; linarith [hq0]
    · rintro rfl; linarith [hq1]
  -- Strict integrating-factor positivity on `[sStar, 1)`.
  have hφ_right_pos : ∀ z ∈ Ico sStar 1, 0 < φ z := by
    let g : ℝ → ℝ := fun z => Real.exp (αp * z) * (deriv φ z - αp * φ z)
    have hg_deriv : ∀ z, HasDerivAt g (Real.exp (αp * z) * (-q z)) z := fun z => by
      have hexp : HasDerivAt (fun x => Real.exp (αp * x)) (Real.exp (αp * z) * αp) z := by
        simpa using ((hasDerivAt_id z).const_mul αp).exp
      have hbr : HasDerivAt (fun x => deriv φ x - αp * φ x)
          ((αp ^ 2 * φ z - q z) - αp * deriv φ z) z :=
        (hφ_d2 z).sub (((hφ_d1 z).congr_deriv (hφ_d1 z).deriv.symm).const_mul αp)
      convert hexp.mul hbr using 1; ring
    have hg_smono : StrictMonoOn g (Icc sStar 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc sStar 1)
      · exact fun z _ => (hg_deriv z).continuousAt.continuousWithinAt
      · intro z hz
        rw [(hg_deriv z).deriv, interior_Icc] at *
        have hq_neg : q z < 0 := by rw [← hs_zero]; exact hq_anti hz.1
        exact mul_pos (Real.exp_pos _) (by linarith)
    have hg1 : g 1 = 0 := by simp [g, hφ1, hφ'_1]
    have hg_neg : ∀ z ∈ Ico sStar 1, deriv φ z - αp * φ z < 0 := by
      intro z hz
      have hlt_g : g z < g 1 := hg_smono ⟨hz.1, hz.2.le⟩ ⟨hs_mem.2, le_rfl⟩ hz.2
      rw [hg1] at hlt_g
      exact neg_of_mul_neg_right hlt_g (Real.exp_pos _).le
    let h : ℝ → ℝ := fun z => Real.exp (-(αp * z)) * φ z
    have hh_deriv : ∀ z, HasDerivAt h (Real.exp (-(αp * z)) * (deriv φ z - αp * φ z)) z := fun z => by
      have hexp : HasDerivAt (fun x => Real.exp (-(αp * x))) (Real.exp (-(αp * z)) * (-αp)) z := by
        simpa using ((hasDerivAt_id z).const_mul αp).neg.exp
      have hφd : HasDerivAt φ (deriv φ z) z := (hφ_d1 z).congr_deriv (hφ_d1 z).deriv.symm
      convert hexp.mul hφd using 1; ring
    have hh_santi : StrictAntiOn h (Icc sStar 1) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc sStar 1)
      · exact fun z _ => (hh_deriv z).continuousAt.continuousWithinAt
      · intro z hz
        rw [(hh_deriv z).deriv, interior_Icc] at *
        exact mul_neg_of_pos_of_neg (Real.exp_pos _) (hg_neg z ⟨hz.1.le, hz.2⟩)
    intro z hz
    have hgt : h 1 < h z := hh_santi ⟨hz.1, hz.2.le⟩ ⟨hs_mem.2, le_rfl⟩ hz.2
    have hh1 : h 1 = 0 := by simp [h, hφ1]
    rw [hh1] at hgt
    exact pos_of_mul_pos_right hgt (Real.exp_pos _).le
  by_cases hle : z' ≤ sStar
  · -- Compare `φ(z)` with `c * sinh(αp z)` on `[0, sStar]`, where `c = φ(sStar) / sinh(αp sStar) > 0`.
    have hφs_pos : 0 < φ sStar := hφ_right_pos sStar ⟨le_rfl, hs_open.2⟩
    have hshs_pos : 0 < Real.sinh (αp * sStar) := Real.sinh_pos_iff.mpr (mul_pos hαp hs_open.1)
    set c := φ sStar / Real.sinh (αp * sStar)
    have hc_pos : 0 < c := div_pos hφs_pos hshs_pos
    let w : ℝ → ℝ := fun z => φ z - c * Real.sinh (αp * z)
    have hw_d1 : ∀ z, HasDerivAt w (deriv φ z - c * (Real.cosh (αp * z) * αp)) z := fun z => by
      have h1 := (hφ_d1 z).congr_deriv (hφ_d1 z).deriv.symm
      have h2 : HasDerivAt (fun x => c * Real.sinh (αp * x)) (c * (Real.cosh (αp * z) * αp)) z :=
        ((Real.hasDerivAt_sinh (αp * z)).comp z (by simpa using (hasDerivAt_id z).const_mul αp)).const_mul c
      exact h1.sub h2
    have hw_d2 : ∀ z, HasDerivAt (deriv w) (αp ^ 2 * φ z - q z - c * αp ^ 2 * Real.sinh (αp * z)) z := fun z => by
      have heq : deriv w = fun x => deriv φ x - c * (Real.cosh (αp * x) * αp) :=
        funext fun x => (hw_d1 x).deriv
      rw [heq]
      have h2 : HasDerivAt (fun x => c * (Real.cosh (αp * x) * αp)) (c * (Real.sinh (αp * z) * αp * αp)) z :=
        (((Real.hasDerivAt_cosh (αp * z)).comp z (by simpa using (hasDerivAt_id z).const_mul αp)).mul_const αp).const_mul c
      convert (hφ_d2 z).sub h2 using 1; ring
    have hw_nn : ∀ z ∈ Icc (0 : ℝ) sStar, 0 ≤ w z := by
      apply elliptic_min_principle_1d hs_open.1 (sq_pos_of_pos hαp)
      · exact fun z _ => (hw_d1 z).continuousAt.continuousWithinAt
      · exact fun z _ => (hw_d1 z).differentiableAt
      · exact fun z _ => (hw_d2 z).differentiableAt
      · simp [w, hφ0]
      · dsimp [w, c]; rw [div_mul_cancel₀ _ hshs_pos.ne', sub_self]
      · intro z hz
        rw [(hw_d2 z).deriv]
        have hq_nn : 0 ≤ q z := by rw [← hs_zero]; exact hq_anti.antitone hz.2.le
        dsimp [w]; linarith
    have hw_z' := hw_nn z' ⟨hz'.1.le, hle⟩
    have hsh_z' : 0 < c * Real.sinh (αp * z') := mul_pos hc_pos (Real.sinh_pos_iff.mpr (mul_pos hαp hz'.1))
    dsimp [w] at hw_z'
    linarith
  · push Not at hle
    exact hφ_right_pos z' ⟨hle.le, hz'.2⟩

/-- Helper: if `f(x) = c₁ sinh(α x) + c₂ sinh(α(1 - x))` (`α > 0`) is nonpositive at both
endpoints of `[a, b]` (`a < b`), then `f(x) ≤ 0` on `[a, b]`. -/
private lemma sinh_comb_nonpos_of_endpoints {α c₁ c₂ a b : ℝ} (hα : 0 < α) (hab : a < b)
    (ha : c₁ * Real.sinh (α * a) + c₂ * Real.sinh (α * (1 - a)) ≤ 0)
    (hb : c₁ * Real.sinh (α * b) + c₂ * Real.sinh (α * (1 - b)) ≤ 0) :
    ∀ x ∈ Icc a b, c₁ * Real.sinh (α * x) + c₂ * Real.sinh (α * (1 - x)) ≤ 0 := by
  let f : ℝ → ℝ := fun x => c₁ * Real.sinh (α * x) + c₂ * Real.sinh (α * (1 - x))
  have hf1 : ∀ x, HasDerivAt f (c₁ * (Real.cosh (α * x) * α) - c₂ * (Real.cosh (α * (1 - x)) * α)) x := fun x => by
    have h1 : HasDerivAt (fun t => c₁ * Real.sinh (α * t)) (c₁ * (Real.cosh (α * x) * α)) x := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_sinh (α * x)).comp x (by simpa using (hasDerivAt_id x).const_mul α)).const_mul c₁
    have h0 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hlin : HasDerivAt (fun t : ℝ => α * (1 - t)) (-α) x := by
      convert h0.const_mul α using 1; ring
    have h2 : HasDerivAt (fun t => c₂ * Real.sinh (α * (1 - t))) (c₂ * (Real.cosh (α * (1 - x)) * (-α))) x := by
      simpa [Function.comp_def] using ((Real.hasDerivAt_sinh (α * (1 - x))).comp x hlin).const_mul c₂
    convert h1.add h2 using 1; ring
  have hf2 : ∀ x, HasDerivAt (deriv f) (α ^ 2 * f x) x := fun x => by
    have heq : deriv f = fun t => c₁ * (Real.cosh (α * t) * α) - c₂ * (Real.cosh (α * (1 - t)) * α) :=
      funext fun t => (hf1 t).deriv
    rw [heq]
    have h1 : HasDerivAt (fun t => c₁ * (Real.cosh (α * t) * α)) (c₁ * (Real.sinh (α * x) * α * α)) x := by
      simpa [Function.comp_def] using
        (((Real.hasDerivAt_cosh (α * x)).comp x (by simpa using (hasDerivAt_id x).const_mul α)).mul_const α).const_mul c₁
    have h0 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hlin : HasDerivAt (fun t : ℝ => α * (1 - t)) (-α) x := by
      convert h0.const_mul α using 1; ring
    have h2 : HasDerivAt (fun t => c₂ * (Real.cosh (α * (1 - t)) * α)) (c₂ * (Real.sinh (α * (1 - x)) * (-α) * α)) x := by
      simpa [Function.comp_def] using (((Real.hasDerivAt_cosh (α * (1 - x))).comp x hlin).mul_const α).const_mul c₂
    convert h1.sub h2 using 1; dsimp [f]; ring
  exact elliptic_max_principle_1d hab (sq_pos_of_pos hα)
    (fun x _ => (hf1 x).continuousAt.continuousWithinAt)
    (fun x _ => (hf1 x).differentiableAt)
    (fun x _ => (hf2 x).differentiableAt)
    ha hb (fun x _ => by rw [(hf2 x).deriv])

set_option maxHeartbeats 400000 in
/-- **Theorem 1(b)(i) — Strict pointwise Green's function comparison `0 < G_NS(z, z') < G_FS(z, z')`
on `(0, 1)²` (Step 1.6 item 2):** for all `0 < αm < αp` and `(z, z') ∈ (0, 1)²`,
1. `G_NS(0, z') = G_NS(1, z') = 0` and `∂_z G_NS(0, z') = ∂_z G_NS(1, z') = 0`;
2. `0 < G_NS(z, z') < G_FS(z, z')`. -/
theorem theorem1_part_b_i_strict_green_comparison {αp αm : ℝ} (hαm : 0 < αm) (hlt : αm < αp)
    {z z' : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (hz' : z' ∈ Ioo (0 : ℝ) 1) :
    greenNS αp αm 0 z' = 0 ∧ greenNS αp αm 1 z' = 0 ∧
    HasDerivAt (fun x => greenNS αp αm x z') 0 0 ∧
    HasDerivAt (fun x => greenNS αp αm x z') 0 1 ∧
    0 < greenNS αp αm z z' ∧ greenNS αp αm z z' < greenFS αp αm z z' := by
  have hαp : 0 < αp := lt_trans hαm hlt
  have hden : 0 < αp ^ 2 - αm ^ 2 := by nlinarith
  have hsh_m : 0 < Real.sinh αm := Real.sinh_pos_iff.mpr hαm
  have hsh_p : 0 < Real.sinh αp := Real.sinh_pos_iff.mpr hαp
  obtain ⟨hM01_pos, hM_lt⟩ := green_matrix_order hαm hlt
  have hM00_pos : 0 < greenM00 αp αm := lt_trans hM01_pos hM_lt
  have hMden : 0 < greenM00 αp αm ^ 2 - greenM01 αp αm ^ 2 := by nlinarith
  set A := greenA αp αm z'
  set B := greenB αp αm z'
  have hA_neg : A < 0 := by
    dsimp [A, greenA]
    have hphi := green_phi_pos hαm hlt (show 1 - z' ∈ Ioo (0 : ℝ) 1 from ⟨by linarith [hz'.2], by linarith [hz'.1]⟩)
    rw [sub_sub_cancel] at hphi
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hphi) hMden
  have hB_neg : B < 0 := by
    dsimp [B, greenB]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (green_phi_pos hαm hlt hz')) hMden
  -- Step 1: Strict upper bound `G_NS(z, z') < G_FS(z, z')` directly from `A < 0, B < 0, hB > 0`!
  have hlt_FS : greenNS αp αm z z' < greenFS αp αm z z' := by
    unfold greenNS
    have hh1 : 0 < hB αp αm (1 - z) := hB_pos hαm hlt ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have hh2 : 0 < hB αp αm z := hB_pos hαm hlt hz
    change greenFS αp αm z z' + A * hB αp αm (1 - z) + B * hB αp αm z < greenFS αp αm z z'
    nlinarith
  -- Step 2: Regularity and ODE for `w(x) := greenNS αp αm x z'` on `[0, 1]`.
  let w : ℝ → ℝ := fun x => greenNS αp αm x z'
  let v : ℝ → ℝ := fun x =>
    greenDirichlet αm x z' + A * (Real.sinh (αm * x) / Real.sinh αm) +
      B * (Real.sinh (αm * (1 - x)) / Real.sinh αm)
  -- Helper derivatives of `hB`
  have hhB_d1 : ∀ x, HasDerivAt (hB αp αm)
      ((-(αm * Real.cosh (αm * (1 - x)) / Real.sinh αm) +
        αp * Real.cosh (αp * (1 - x)) / Real.sinh αp) / (αp ^ 2 - αm ^ 2)) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hm : HasDerivAt (fun t : ℝ => Real.sinh (αm * (1 - t)) / Real.sinh αm)
        ((Real.cosh (αm * (1 - x)) * (αm * (-1))) / Real.sinh αm) x :=
      ((Real.hasDerivAt_sinh _).comp x (h1.const_mul αm)).div_const _
    have hp : HasDerivAt (fun t : ℝ => Real.sinh (αp * (1 - t)) / Real.sinh αp)
        ((Real.cosh (αp * (1 - x)) * (αp * (-1))) / Real.sinh αp) x :=
      ((Real.hasDerivAt_sinh _).comp x (h1.const_mul αp)).div_const _
    convert (hm.sub hp).div_const (αp ^ 2 - αm ^ 2) using 1
    · ext t; simp [hB]
    · ring
  have hhB_d2 : ∀ x, HasDerivAt (deriv (hB αp αm))
      (αp ^ 2 * hB αp αm x - Real.sinh (αm * (1 - x)) / Real.sinh αm) x := fun x => by
    have heq : deriv (hB αp αm) = fun t =>
        ((-(αm * Real.cosh (αm * (1 - t)) / Real.sinh αm) +
          αp * Real.cosh (αp * (1 - t)) / Real.sinh αp) / (αp ^ 2 - αm ^ 2)) :=
      funext fun t => (hhB_d1 t).deriv
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hm : HasDerivAt (fun t : ℝ => -(αm * Real.cosh (αm * (1 - t)) / Real.sinh αm))
        (-(αm * (Real.sinh (αm * (1 - x)) * (αm * (-1))) / Real.sinh αm)) x :=
      (((Real.hasDerivAt_cosh _).comp x (h1.const_mul αm)).const_mul αm |>.div_const _).neg
    have hp : HasDerivAt (fun t : ℝ => αp * Real.cosh (αp * (1 - t)) / Real.sinh αp)
        (αp * (Real.sinh (αp * (1 - x)) * (αp * (-1))) / Real.sinh αp) x :=
      ((Real.hasDerivAt_cosh _).comp x (h1.const_mul αp)).const_mul αp |>.div_const _
    convert (hm.add hp).div_const (αp ^ 2 - αm ^ 2) using 1
    unfold hB; field_simp [hden.ne', hsh_m.ne', hsh_p.ne']; ring
  -- Explicit piecewise formula for `greenFS_d1`:
  let gFS_d1 : ℝ → ℝ := fun x =>
    if x ≤ z' then
      (Real.cosh (αm * x) * Real.sinh (αm * (1 - z')) / Real.sinh αm -
       Real.cosh (αp * x) * Real.sinh (αp * (1 - z')) / Real.sinh αp) / (αp ^ 2 - αm ^ 2)
    else
      (-Real.sinh (αm * z') * Real.cosh (αm * (1 - x)) / Real.sinh αm -
       (-Real.sinh (αp * z') * Real.cosh (αp * (1 - x)) / Real.sinh αp)) / (αp ^ 2 - αm ^ 2)
  have hgFS_left_d1 : ∀ x ≤ z', HasDerivWithinAt (fun t => greenFS αp αm t z') (gFS_d1 x) (Iic z') x := by
    intro x hx
    have hEq : EqOn (fun t => greenFS αp αm t z')
        (fun t => (Real.sinh (αm * t) * Real.sinh (αm * (1 - z')) / (αm * Real.sinh αm) -
          Real.sinh (αp * t) * Real.sinh (αp * (1 - z')) / (αp * Real.sinh αp)) / (αp ^ 2 - αm ^ 2))
        (Iic z') := fun t ht => by
      simp [greenFS, greenDirichlet, min_eq_left ht, max_eq_right ht]
    have hd : HasDerivAt
        (fun t => (Real.sinh (αm * t) * Real.sinh (αm * (1 - z')) / (αm * Real.sinh αm) -
          Real.sinh (αp * t) * Real.sinh (αp * (1 - z')) / (αp * Real.sinh αp)) / (αp ^ 2 - αm ^ 2))
        (gFS_d1 x) x := by
      have hm : HasDerivAt (fun t => Real.sinh (αm * t) * Real.sinh (αm * (1 - z')) / (αm * Real.sinh αm))
          (Real.cosh (αm * x) * αm * Real.sinh (αm * (1 - z')) / (αm * Real.sinh αm)) x :=
        (((Real.hasDerivAt_sinh (αm * x)).comp x (by simpa using (hasDerivAt_id x).const_mul αm)).mul_const
          (Real.sinh (αm * (1 - z')))).div_const (αm * Real.sinh αm)
      have hp : HasDerivAt (fun t => Real.sinh (αp * t) * Real.sinh (αp * (1 - z')) / (αp * Real.sinh αp))
          (Real.cosh (αp * x) * αp * Real.sinh (αp * (1 - z')) / (αp * Real.sinh αp)) x :=
        (((Real.hasDerivAt_sinh (αp * x)).comp x (by simpa using (hasDerivAt_id x).const_mul αp)).mul_const
          (Real.sinh (αp * (1 - z')))).div_const (αp * Real.sinh αp)
      convert (hm.sub hp).div_const (αp ^ 2 - αm ^ 2) using 1
      dsimp only [gFS_d1]; simp only [hx, ↓reduceIte]
      field_simp [hαm.ne', hαp.ne', hsh_m.ne', hsh_p.ne', hden.ne']
    exact hd.hasDerivWithinAt.congr hEq (hEq hx)
  have hgFS_right_d1 : ∀ x ≥ z', HasDerivWithinAt (fun t => greenFS αp αm t z') (gFS_d1 x) (Ici z') x := by
    intro x hx
    have hEq : EqOn (fun t => greenFS αp αm t z')
        (fun t => (Real.sinh (αm * z') * Real.sinh (αm * (1 - t)) / (αm * Real.sinh αm) -
          Real.sinh (αp * z') * Real.sinh (αp * (1 - t)) / (αp * Real.sinh αp)) / (αp ^ 2 - αm ^ 2))
        (Ici z') := fun t ht => by
      simp [greenFS, greenDirichlet, min_eq_right ht, max_eq_left ht]
    have hd : HasDerivAt
        (fun t => (Real.sinh (αm * z') * Real.sinh (αm * (1 - t)) / (αm * Real.sinh αm) -
          Real.sinh (αp * z') * Real.sinh (αp * (1 - t)) / (αp * Real.sinh αp)) / (αp ^ 2 - αm ^ 2))
        (gFS_d1 x) x := by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      have hm : HasDerivAt (fun t => Real.sinh (αm * z') * Real.sinh (αm * (1 - t)) / (αm * Real.sinh αm))
          (Real.sinh (αm * z') * (Real.cosh (αm * (1 - x)) * (αm * (-1))) / (αm * Real.sinh αm)) x :=
        (((Real.hasDerivAt_sinh (αm * (1 - x))).comp x (h1.const_mul αm)).const_mul
          (Real.sinh (αm * z'))).div_const (αm * Real.sinh αm)
      have hp : HasDerivAt (fun t => Real.sinh (αp * z') * Real.sinh (αp * (1 - t)) / (αp * Real.sinh αp))
          (Real.sinh (αp * z') * (Real.cosh (αp * (1 - x)) * (αp * (-1))) / (αp * Real.sinh αp)) x :=
        (((Real.hasDerivAt_sinh (αp * (1 - x))).comp x (h1.const_mul αp)).const_mul
          (Real.sinh (αp * z'))).div_const (αp * Real.sinh αp)
      convert (hm.sub hp).div_const (αp ^ 2 - αm ^ 2) using 1
      by_cases hxz : x = z'
      · rw [hxz]
        dsimp only [gFS_d1]; simp only [le_rfl, ↓reduceIte]
        have hadd_m : Real.cosh (αm * z') * Real.sinh (αm * (1 - z')) +
            Real.sinh (αm * z') * Real.cosh (αm * (1 - z')) = Real.sinh αm := by
          have := Real.sinh_add (αm * z') (αm * (1 - z'))
          rw [show αm * z' + αm * (1 - z') = αm by ring] at this; linarith
        have hadd_p : Real.cosh (αp * z') * Real.sinh (αp * (1 - z')) +
            Real.sinh (αp * z') * Real.cosh (αp * (1 - z')) = Real.sinh αp := by
          have := Real.sinh_add (αp * z') (αp * (1 - z'))
          rw [show αp * z' + αp * (1 - z') = αp by ring] at this; linarith
        have hcancel : Real.cosh (αm * z') * Real.sinh (αm * (1 - z')) / Real.sinh αm -
            Real.cosh (αp * z') * Real.sinh (αp * (1 - z')) / Real.sinh αp =
            -(Real.sinh (αm * z') * Real.cosh (αm * (1 - z')) / Real.sinh αm) +
            Real.sinh (αp * z') * Real.cosh (αp * (1 - z')) / Real.sinh αp := by
          have h1m : Real.cosh (αm * z') * Real.sinh (αm * (1 - z')) / Real.sinh αm +
              Real.sinh (αm * z') * Real.cosh (αm * (1 - z')) / Real.sinh αm = 1 := by
            rw [← add_div, hadd_m, div_self hsh_m.ne']
          have h1p : Real.cosh (αp * z') * Real.sinh (αp * (1 - z')) / Real.sinh αp +
              Real.sinh (αp * z') * Real.cosh (αp * (1 - z')) / Real.sinh αp = 1 := by
            rw [← add_div, hadd_p, div_self hsh_p.ne']
          linarith
        rw [hcancel]
        field_simp [hαm.ne', hαp.ne', hsh_m.ne', hsh_p.ne', hden.ne']; ring
      · have hgt : ¬ x ≤ z' := not_le.mpr (lt_of_le_of_ne hx (Ne.symm hxz))
        dsimp only [gFS_d1]; simp only [hgt, ↓reduceIte]
        field_simp [hαm.ne', hαp.ne', hsh_m.ne', hsh_p.ne', hden.ne']
    exact hd.hasDerivWithinAt.congr hEq (hEq hx)
  have hgFS_d1 : ∀ x : ℝ, HasDerivAt (fun t => greenFS αp αm t z') (gFS_d1 x) x := by
    intro x
    rcases lt_trichotomy x z' with hlt_x | hxz | hgt_x
    · exact (hgFS_left_d1 x hlt_x.le).hasDerivAt (Iic_mem_nhds hlt_x)
    · subst hxz
      have hu := (hgFS_left_d1 x le_rfl).union (hgFS_right_d1 x le_rfl)
      rw [Set.Iic_union_Ici] at hu
      exact hasDerivWithinAt_univ.mp hu
    · exact (hgFS_right_d1 x hgt_x.le).hasDerivAt (Ici_mem_nhds hgt_x)
  have hgFS_d2 : ∀ x : ℝ, HasDerivAt gFS_d1 (αp ^ 2 * greenFS αp αm x z' - greenDirichlet αm x z') x := by
    intro x
    have hleft : ∀ y ≤ z', HasDerivWithinAt gFS_d1 (αp ^ 2 * greenFS αp αm y z' - greenDirichlet αm y z') (Iic z') y := by
      intro y hy
      have hEq : EqOn gFS_d1
          (fun t => (Real.cosh (αm * t) * Real.sinh (αm * (1 - z')) / Real.sinh αm -
            Real.cosh (αp * t) * Real.sinh (αp * (1 - z')) / Real.sinh αp) / (αp ^ 2 - αm ^ 2))
          (Iic z') := fun t ht => by dsimp only [gFS_d1]; simp only [Set.mem_Iic.mp ht, ↓reduceIte]
      have hd : HasDerivAt
          (fun t => (Real.cosh (αm * t) * Real.sinh (αm * (1 - z')) / Real.sinh αm -
            Real.cosh (αp * t) * Real.sinh (αp * (1 - z')) / Real.sinh αp) / (αp ^ 2 - αm ^ 2))
          (αp ^ 2 * greenFS αp αm y z' - greenDirichlet αm y z') y := by
        have hm : HasDerivAt (fun t => Real.cosh (αm * t) * Real.sinh (αm * (1 - z')) / Real.sinh αm)
            (Real.sinh (αm * y) * αm * Real.sinh (αm * (1 - z')) / Real.sinh αm) y :=
          (((Real.hasDerivAt_cosh (αm * y)).comp y (by simpa using (hasDerivAt_id y).const_mul αm)).mul_const
            (Real.sinh (αm * (1 - z')))).div_const (Real.sinh αm)
        have hp : HasDerivAt (fun t => Real.cosh (αp * t) * Real.sinh (αp * (1 - z')) / Real.sinh αp)
            (Real.sinh (αp * y) * αp * Real.sinh (αp * (1 - z')) / Real.sinh αp) y :=
          (((Real.hasDerivAt_cosh (αp * y)).comp y (by simpa using (hasDerivAt_id y).const_mul αp)).mul_const
            (Real.sinh (αp * (1 - z')))).div_const (Real.sinh αp)
        convert (hm.sub hp).div_const (αp ^ 2 - αm ^ 2) using 1
        dsimp only [greenFS, greenDirichlet]; rw [min_eq_left hy, max_eq_right hy]
        field_simp [hαm.ne', hαp.ne', hsh_m.ne', hsh_p.ne', hden.ne']; ring
      exact hd.hasDerivWithinAt.congr hEq (hEq hy)
    have hright : ∀ y ≥ z', HasDerivWithinAt gFS_d1 (αp ^ 2 * greenFS αp αm y z' - greenDirichlet αm y z') (Ici z') y := by
      intro y hy
      have hEq : EqOn gFS_d1
          (fun t => (-Real.sinh (αm * z') * Real.cosh (αm * (1 - t)) / Real.sinh αm -
            (-Real.sinh (αp * z') * Real.cosh (αp * (1 - t)) / Real.sinh αp)) / (αp ^ 2 - αm ^ 2))
          (Ici z') := fun t ht => by
        by_cases htz : t = z'
        · rw [htz]; dsimp only [gFS_d1]; simp only [le_rfl, ↓reduceIte]
          have hadd_m : Real.cosh (αm * z') * Real.sinh (αm * (1 - z')) +
              Real.sinh (αm * z') * Real.cosh (αm * (1 - z')) = Real.sinh αm := by
            have := Real.sinh_add (αm * z') (αm * (1 - z'))
            rw [show αm * z' + αm * (1 - z') = αm by ring] at this; linarith
          have hadd_p : Real.cosh (αp * z') * Real.sinh (αp * (1 - z')) +
              Real.sinh (αp * z') * Real.cosh (αp * (1 - z')) = Real.sinh αp := by
            have := Real.sinh_add (αp * z') (αp * (1 - z'))
            rw [show αp * z' + αp * (1 - z') = αp by ring] at this; linarith
          have h1m : Real.cosh (αm * z') * Real.sinh (αm * (1 - z')) / Real.sinh αm +
              Real.sinh (αm * z') * Real.cosh (αm * (1 - z')) / Real.sinh αm = 1 := by
            rw [← add_div, hadd_m, div_self hsh_m.ne']
          have h1p : Real.cosh (αp * z') * Real.sinh (αp * (1 - z')) / Real.sinh αp +
              Real.sinh (αp * z') * Real.cosh (αp * (1 - z')) / Real.sinh αp = 1 := by
            rw [← add_div, hadd_p, div_self hsh_p.ne']
          have hnum : Real.cosh (αm * z') * Real.sinh (αm * (1 - z')) / Real.sinh αm -
              Real.cosh (αp * z') * Real.sinh (αp * (1 - z')) / Real.sinh αp =
              -Real.sinh (αm * z') * Real.cosh (αm * (1 - z')) / Real.sinh αm -
              (-Real.sinh (αp * z') * Real.cosh (αp * (1 - z')) / Real.sinh αp) := by
            have hneg1 : -Real.sinh (αm * z') * Real.cosh (αm * (1 - z')) / Real.sinh αm =
                -(Real.sinh (αm * z') * Real.cosh (αm * (1 - z')) / Real.sinh αm) := by ring
            have hneg2 : -Real.sinh (αp * z') * Real.cosh (αp * (1 - z')) / Real.sinh αp =
                -(Real.sinh (αp * z') * Real.cosh (αp * (1 - z')) / Real.sinh αp) := by ring
            linarith
          rw [hnum]
        · have hgt : ¬ t ≤ z' := not_le.mpr (lt_of_le_of_ne ht (Ne.symm htz))
          dsimp only [gFS_d1]; simp only [hgt, ↓reduceIte]
      have hd : HasDerivAt
          (fun t => (-Real.sinh (αm * z') * Real.cosh (αm * (1 - t)) / Real.sinh αm -
            (-Real.sinh (αp * z') * Real.cosh (αp * (1 - t)) / Real.sinh αp)) / (αp ^ 2 - αm ^ 2))
          (αp ^ 2 * greenFS αp αm y z' - greenDirichlet αm y z') y := by
        have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) y := by simpa using (hasDerivAt_id y).const_sub (1 : ℝ)
        have hm : HasDerivAt (fun t => -Real.sinh (αm * z') * Real.cosh (αm * (1 - t)) / Real.sinh αm)
            ((-Real.sinh (αm * z')) * (Real.sinh (αm * (1 - y)) * (αm * (-1))) / Real.sinh αm) y :=
          (((Real.hasDerivAt_cosh (αm * (1 - y))).comp y (h1.const_mul αm)).const_mul
            (-Real.sinh (αm * z'))).div_const (Real.sinh αm)
        have hp : HasDerivAt (fun t => -Real.sinh (αp * z') * Real.cosh (αp * (1 - t)) / Real.sinh αp)
            ((-Real.sinh (αp * z')) * (Real.sinh (αp * (1 - y)) * (αp * (-1))) / Real.sinh αp) y :=
          (((Real.hasDerivAt_cosh (αp * (1 - y))).comp y (h1.const_mul αp)).const_mul
            (-Real.sinh (αp * z'))).div_const (Real.sinh αp)
        convert (hm.sub hp).div_const (αp ^ 2 - αm ^ 2) using 1
        dsimp only [greenFS, greenDirichlet]; rw [min_eq_right hy, max_eq_left hy]
        field_simp [hαm.ne', hαp.ne', hsh_m.ne', hsh_p.ne', hden.ne']; ring
      exact hd.hasDerivWithinAt.congr hEq (hEq hy)
    rcases lt_trichotomy x z' with hlt_x | hxz | hgt_x
    · exact (hleft x hlt_x.le).hasDerivAt (Iic_mem_nhds hlt_x)
    · subst hxz
      have hu := (hleft x le_rfl).union (hright x le_rfl)
      rw [Set.Iic_union_Ici] at hu
      exact hasDerivWithinAt_univ.mp hu
    · exact (hright x hgt_x.le).hasDerivAt (Ici_mem_nhds hgt_x)
  -- Derivatives and boundary conditions of `w(x) = greenNS αp αm x z'`:
  have hw_d1 : ∀ x : ℝ, HasDerivAt w
      (gFS_d1 x - A * deriv (hB αp αm) (1 - x) + B * deriv (hB αp αm) x) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have ha := (((hhB_d1 (1 - x)).congr_deriv (hhB_d1 (1 - x)).deriv.symm).comp x h1).const_mul A
    have hb := ((hhB_d1 x).congr_deriv (hhB_d1 x).deriv.symm).const_mul B
    convert ((hgFS_d1 x).add ha).add hb using 1
    · ext t; rfl
    · ring
  have hw_d2 : ∀ x : ℝ, HasDerivAt (deriv w) (αp ^ 2 * w x - v x) x := fun x => by
    have heq : deriv w = fun t => gFS_d1 t - A * deriv (hB αp αm) (1 - t) + B * deriv (hB αp αm) t :=
      funext fun t => (hw_d1 t).deriv
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have ha := ((hhB_d2 (1 - x)).comp x h1).const_mul A
    have hb := (hhB_d2 x).const_mul B
    convert ((hgFS_d2 x).sub ha).add hb using 1
    · ext t; rfl
    · simp only [w, v, greenNS, sub_sub_cancel]; ring
  have hw0 : w 0 = 0 := by
    simp [w, greenNS, greenFS, greenDirichlet, hB, min_eq_left hz'.1.le, hsh_m.ne', hsh_p.ne']
  have hw1 : w 1 = 0 := by
    simp [w, greenNS, greenFS, greenDirichlet, hB, max_eq_left hz'.2.le, hsh_m.ne', hsh_p.ne']
  have hw'_0_val : gFS_d1 0 - A * deriv (hB αp αm) (1 - 0) + B * deriv (hB αp αm) 0 = 0 := by
    simp only [sub_zero, gFS_d1, hz'.1.le, ↓reduceIte, mul_zero, Real.cosh_zero, one_mul]
    rw [(hhB_d1 1).deriv, (hhB_d1 0).deriv]
    simp only [sub_self, sub_zero, mul_zero, Real.cosh_zero, mul_one]
    have hM00_eq : (-(αm * Real.cosh αm / Real.sinh αm) + αp * Real.cosh αp / Real.sinh αp) / (αp ^ 2 - αm ^ 2) =
        greenM00 αp αm := by
      unfold greenM00; rw [Real.coth_eq_cosh_div_sinh, Real.coth_eq_cosh_div_sinh]; ring
    have hM01_eq : (-(αm / Real.sinh αm) + αp / Real.sinh αp) / (αp ^ 2 - αm ^ 2) = -greenM01 αp αm := by
      unfold greenM01; ring
    rw [hM00_eq, hM01_eq]
    have hhBz' : (Real.sinh (αm * (1 - z')) / Real.sinh αm - Real.sinh (αp * (1 - z')) / Real.sinh αp) /
        (αp ^ 2 - αm ^ 2) = hB αp αm z' := rfl
    rw [hhBz']
    dsimp [A, B, greenA, greenB]
    field_simp [hMden.ne']; ring
  have hw'_1_val : gFS_d1 1 - A * deriv (hB αp αm) (1 - 1) + B * deriv (hB αp αm) 1 = 0 := by
    simp only [sub_self, gFS_d1, show ¬ (1 : ℝ) ≤ z' by linarith [hz'.2], ↓reduceIte, mul_zero,
      Real.cosh_zero, mul_one]
    rw [(hhB_d1 0).deriv, (hhB_d1 1).deriv]
    simp only [sub_self, sub_zero, mul_zero, Real.cosh_zero, mul_one]
    have hM00_eq : (-(αm * Real.cosh αm / Real.sinh αm) + αp * Real.cosh αp / Real.sinh αp) / (αp ^ 2 - αm ^ 2) =
        greenM00 αp αm := by
      unfold greenM00; rw [Real.coth_eq_cosh_div_sinh, Real.coth_eq_cosh_div_sinh]; ring
    have hM01_eq : (-(αm / Real.sinh αm) + αp / Real.sinh αp) / (αp ^ 2 - αm ^ 2) = -greenM01 αp αm := by
      unfold greenM01; ring
    rw [hM00_eq, hM01_eq]
    have hhB1z' : (-Real.sinh (αm * z') / Real.sinh αm - -Real.sinh (αp * z') / Real.sinh αp) /
        (αp ^ 2 - αm ^ 2) = -hB αp αm (1 - z') := by
      unfold hB; simp only [sub_sub_cancel]; ring
    rw [hhB1z']
    dsimp [A, B, greenA, greenB]
    field_simp [hMden.ne']; ring
  have hw'_0 : HasDerivAt w 0 0 := (hw_d1 0).congr_deriv hw'_0_val
  have hw'_1 : HasDerivAt w 0 1 := (hw_d1 1).congr_deriv hw'_1_val
  -- Step 3: Prove `0 < v z'` using our 2-line integrating factor!
  have hv0 : v 0 = B := by
    simp [v, greenDirichlet, min_eq_left hz'.1.le, hsh_m.ne']
  have hv1 : v 1 = A := by
    simp [v, greenDirichlet, max_eq_left hz'.2.le, hsh_m.ne']
  have hv_cont : Continuous v := by unfold v greenDirichlet; fun_prop
  -- Explicit linear-combination representation of `v` on `[0, z']` and `[z', 1]`:
  set cL : ℝ := Real.sinh (αm * (1 - z')) / (αm * Real.sinh αm) + A / Real.sinh αm
  set cR : ℝ := Real.sinh (αm * z') / (αm * Real.sinh αm) + B / Real.sinh αm
  have hv_left : ∀ x ≤ z', v x = cL * Real.sinh (αm * x) + (B / Real.sinh αm) * Real.sinh (αm * (1 - x)) := by
    intro x hx; dsimp [v, greenDirichlet, cL]; rw [min_eq_left hx, max_eq_right hx]; ring
  have hv_right : ∀ x ≥ z', v x = (A / Real.sinh αm) * Real.sinh (αm * x) + cR * Real.sinh (αm * (1 - x)) := by
    intro x hx; dsimp [v, greenDirichlet, cR]; rw [min_eq_right hx, max_eq_left hx]; ring
  -- Integrating factor forward from `0`: if `v ≤ 0` on `[0, x₀]` (`x₀ > 0`) and `v 0 = B < 0`, then `w > 0` on `(0, x₀]`.
  have hForwardPos : ∀ x₀ ∈ Ioc (0 : ℝ) 1, (∀ x ∈ Icc (0 : ℝ) x₀, v x ≤ 0) →
      ∀ x ∈ Ioc (0 : ℝ) x₀, 0 < w x := by
    intro x₀ hx₀ hv_np
    let gF : ℝ → ℝ := fun x => Real.exp (-(αp * x)) * (deriv w x + αp * w x)
    have hgF_deriv : ∀ x, HasDerivAt gF (Real.exp (-(αp * x)) * (-v x)) x := fun x => by
      have hexp : HasDerivAt (fun t => Real.exp (-(αp * t))) (Real.exp (-(αp * x)) * (-αp)) x := by
        simpa using ((hasDerivAt_id x).const_mul αp).neg.exp
      have hbr : HasDerivAt (fun t => deriv w t + αp * w t) ((αp ^ 2 * w x - v x) + αp * deriv w x) x :=
        (hw_d2 x).add (((hw_d1 x).congr_deriv (hw_d1 x).deriv.symm).const_mul αp)
      convert hexp.mul hbr using 1; ring
    have hgF0 : gF 0 = 0 := by simp [gF, hw0, hw'_0.deriv]
    have hgF_mono : MonotoneOn gF (Icc 0 x₀) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x₀)
      · exact fun x _ => (hgF_deriv x).continuousAt.continuousWithinAt
      · exact fun x _ => (hgF_deriv x).differentiableAt.differentiableWithinAt
      · intro x hx; rw [(hgF_deriv x).deriv]; rw [interior_Icc] at hx
        exact mul_nonneg (Real.exp_pos _).le (by linarith [hv_np x ⟨hx.1.le, hx.2.le⟩])
    -- Moreover `gF'(0) = -B > 0`, so `gF x > 0` for all `x ∈ (0, x₀]`!
    have hgF_pos : ∀ x ∈ Ioc (0 : ℝ) x₀, 0 < gF x := by
      intro x hx
      -- Use MVT on `[0, δ]` where `v < 0` on `[0, δ]` (by continuity of `v` at `0`):
      have hv0_neg : v 0 < 0 := by rw [hv0]; exact hB_neg
      have hv_ev : ∀ᶠ t in 𝓝 (0 : ℝ), v t < 0 := hv_cont.continuousAt.eventually (gt_mem_nhds hv0_neg)
      rw [Metric.eventually_nhds_iff] at hv_ev
      obtain ⟨r, hr_pos, hr⟩ := hv_ev
      set δ := min x (r / 2)
      have hδ_pos : 0 < δ := lt_min hx.1 (half_pos hr_pos)
      obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope gF (fun t => Real.exp (-(αp * t)) * (-v t)) hδ_pos
        (fun t _ => (hgF_deriv t).continuousAt.continuousWithinAt) (fun t _ => hgF_deriv t)
      rw [hgF0, sub_zero, sub_zero] at hce
      have hvc : v c < 0 := hr (by rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; linarith [hc.2, min_le_right x (r / 2)])
      have hpos_slope : 0 < Real.exp (-(αp * c)) * (-v c) := mul_pos (Real.exp_pos _) (by linarith)
      rw [hce, lt_div_iff₀ hδ_pos, zero_mul] at hpos_slope
      have hmono_x : gF δ ≤ gF x := hgF_mono ⟨hδ_pos.le, le_trans (min_le_left _ _) hx.2⟩ ⟨hx.1.le, hx.2⟩ (min_le_left _ _)
      linarith
    let hF : ℝ → ℝ := fun x => Real.exp (αp * x) * w x
    have hhF_deriv : ∀ x, HasDerivAt hF (Real.exp (αp * x) * (deriv w x + αp * w x)) x := fun x => by
      have hexp : HasDerivAt (fun t => Real.exp (αp * t)) (Real.exp (αp * x) * αp) x := by
        simpa using ((hasDerivAt_id x).const_mul αp).exp
      have hwd : HasDerivAt w (deriv w x) x := (hw_d1 x).congr_deriv (hw_d1 x).deriv.symm
      convert hexp.mul hwd using 1; ring
    have hhF_smono : StrictMonoOn hF (Icc 0 x₀) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 x₀)
      · exact fun x _ => (hhF_deriv x).continuousAt.continuousWithinAt
      · intro x hx
        rw [(hhF_deriv x).deriv]; rw [interior_Icc] at hx
        have hg_p := hgF_pos x ⟨hx.1, hx.2.le⟩
        have hbr : 0 < deriv w x + αp * w x := pos_of_mul_pos_right hg_p (Real.exp_pos _).le
        exact mul_pos (Real.exp_pos _) hbr
    intro x hx
    have hgt : hF 0 < hF x := hhF_smono ⟨le_rfl, hx₀.1.le⟩ ⟨hx.1.le, hx.2⟩ hx.1
    have hhF0 : hF 0 = 0 := by simp [hF, hw0]
    rw [hhF0] at hgt
    exact pos_of_mul_pos_right hgt (Real.exp_pos _).le
  -- Integrating factor backward from `1`: if `v ≤ 0` on `[x₁, 1]` (`x₁ < 1`) and `v 1 = A < 0`, then `w > 0` on `[x₁, 1)`.
  have hBackwardPos : ∀ x₁ ∈ Ico (0 : ℝ) 1, (∀ x ∈ Icc x₁ 1, v x ≤ 0) →
      ∀ x ∈ Ico x₁ 1, 0 < w x := by
    intro x₁ hx₁ hv_np
    let gB : ℝ → ℝ := fun x => Real.exp (αp * x) * (deriv w x - αp * w x)
    have hgB_deriv : ∀ x, HasDerivAt gB (Real.exp (αp * x) * (-v x)) x := fun x => by
      have hexp : HasDerivAt (fun t => Real.exp (αp * t)) (Real.exp (αp * x) * αp) x := by
        simpa using ((hasDerivAt_id x).const_mul αp).exp
      have hbr : HasDerivAt (fun t => deriv w t - αp * w t) ((αp ^ 2 * w x - v x) - αp * deriv w x) x :=
        (hw_d2 x).sub (((hw_d1 x).congr_deriv (hw_d1 x).deriv.symm).const_mul αp)
      convert hexp.mul hbr using 1; ring
    have hgB1 : gB 1 = 0 := by simp [gB, hw1, hw'_1.deriv]
    have hgB_mono : MonotoneOn gB (Icc x₁ 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc x₁ 1)
      · exact fun x _ => (hgB_deriv x).continuousAt.continuousWithinAt
      · exact fun x _ => (hgB_deriv x).differentiableAt.differentiableWithinAt
      · intro x hx; rw [(hgB_deriv x).deriv]; rw [interior_Icc] at hx
        exact mul_nonneg (Real.exp_pos _).le (by linarith [hv_np x ⟨hx.1.le, hx.2.le⟩])
    have hgB_neg : ∀ x ∈ Ico x₁ 1, gB x < 0 := by
      intro x hx
      have hv1_neg : v 1 < 0 := by rw [hv1]; exact hA_neg
      have hv_ev : ∀ᶠ t in 𝓝 (1 : ℝ), v t < 0 := hv_cont.continuousAt.eventually (gt_mem_nhds hv1_neg)
      rw [Metric.eventually_nhds_iff] at hv_ev
      obtain ⟨r, hr_pos, hr⟩ := hv_ev
      set δ := min (1 - x) (r / 2)
      have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hx.2) (half_pos hr_pos)
      obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope gB (fun t => Real.exp (αp * t) * (-v t))
        (show 1 - δ < 1 by linarith)
        (fun t _ => (hgB_deriv t).continuousAt.continuousWithinAt) (fun t _ => hgB_deriv t)
      rw [hgB1, zero_sub, sub_sub_cancel] at hce
      have hvc : v c < 0 := hr (by
        rw [Real.dist_eq, abs_lt]
        refine ⟨?_, ?_⟩
        · linarith [hc.1, hr_pos, min_le_right (1 - x) (r / 2)]
        · linarith [hc.2, hr_pos])
      have hpos_slope : 0 < Real.exp (αp * c) * (-v c) := mul_pos (Real.exp_pos _) (by linarith)
      rw [hce, lt_div_iff₀ hδ_pos, zero_mul] at hpos_slope
      have hmono_x : gB x ≤ gB (1 - δ) := hgB_mono ⟨hx.1, hx.2.le⟩ ⟨by linarith [hx.1, min_le_left (1 - x) (r / 2)], by linarith⟩
        (by linarith [min_le_left (1 - x) (r / 2)])
      linarith
    let hB_if : ℝ → ℝ := fun x => Real.exp (-(αp * x)) * w x
    have hhB_if_deriv : ∀ x, HasDerivAt hB_if (Real.exp (-(αp * x)) * (deriv w x - αp * w x)) x := fun x => by
      have hexp : HasDerivAt (fun t => Real.exp (-(αp * t))) (Real.exp (-(αp * x)) * (-αp)) x := by
        simpa using ((hasDerivAt_id x).const_mul αp).neg.exp
      have hwd : HasDerivAt w (deriv w x) x := (hw_d1 x).congr_deriv (hw_d1 x).deriv.symm
      convert hexp.mul hwd using 1; ring
    have hhB_santi : StrictAntiOn hB_if (Icc x₁ 1) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc x₁ 1)
      · exact fun x _ => (hhB_if_deriv x).continuousAt.continuousWithinAt
      · intro x hx
        rw [(hhB_if_deriv x).deriv]; rw [interior_Icc] at hx
        have hg_n := hgB_neg x ⟨hx.1.le, hx.2⟩
        have hbr : deriv w x - αp * w x < 0 := neg_of_mul_neg_right hg_n (Real.exp_pos _).le
        exact mul_neg_of_pos_of_neg (Real.exp_pos _) hbr
    intro x hx
    have hgt : hB_if 1 < hB_if x := hhB_santi ⟨hx.1, hx.2.le⟩ ⟨hx₁.2.le, le_rfl⟩ hx.2
    have hh1 : hB_if 1 = 0 := by simp [hB_if, hw1]
    rw [hh1] at hgt
    exact pos_of_mul_pos_right hgt (Real.exp_pos _).le
  -- Prove `0 < v z'`: otherwise `v ≤ 0` on all of `[0, 1]`, giving `0 < w 1 = 0`!
  have hv_z'_pos : 0 < v z' := by
    by_contra hnp
    push Not at hnp
    have hv_all_np : ∀ x ∈ Icc (0 : ℝ) 1, v x ≤ 0 := by
      intro x hx
      by_cases hxz : x ≤ z'
      · have hle := sinh_comb_nonpos_of_endpoints (c₁ := cL) (c₂ := B / Real.sinh αm) hαm hz'.1
          (by rw [← hv_left 0 hz'.1.le, hv0]; exact hB_neg.le)
          (by rw [← hv_left z' le_rfl]; exact hnp)
        rw [hv_left x hxz]; exact hle x ⟨hx.1, hxz⟩
      · push Not at hxz
        have hle := sinh_comb_nonpos_of_endpoints (c₁ := A / Real.sinh αm) (c₂ := cR) hαm hz'.2
          (by rw [← hv_right z' le_rfl]; exact hnp)
          (by rw [← hv_right 1 hz'.2.le, hv1]; exact hA_neg.le)
        rw [hv_right x hxz.le]; exact hle x ⟨hxz.le, hx.2⟩
    have hw1_pos := hForwardPos 1 ⟨zero_lt_one, le_rfl⟩ hv_all_np 1 ⟨zero_lt_one, le_rfl⟩
    linarith [hw1]
  -- Step 4: Since `v(0) = B < 0 < v(z')` and `v(1) = A < 0 < v(z')`, `cL > 0` and `cR > 0`,
  -- so `v` is strictly increasing on `[0, z']` with root `zL ∈ (0, z')` and strictly decreasing
  -- on `[z', 1]` with root `zR ∈ (z', 1)`.
  have hcL_pos : 0 < cL := by
    have hvz' := hv_left z' le_rfl
    have hsh1 : 0 < Real.sinh (αm * z') := Real.sinh_pos_iff.mpr (mul_pos hαm hz'.1)
    have hsh2 : 0 < Real.sinh (αm * (1 - z')) := Real.sinh_pos_iff.mpr (mul_pos hαm (by linarith [hz'.2]))
    have hBterm : (B / Real.sinh αm) * Real.sinh (αm * (1 - z')) < 0 :=
      mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hB_neg hsh_m) hsh2
    have h1 : 0 < cL * Real.sinh (αm * z') := by linarith
    exact pos_of_mul_pos_left h1 hsh1.le
  have hcR_pos : 0 < cR := by
    have hvz' := hv_right z' le_rfl
    have hsh1 : 0 < Real.sinh (αm * z') := Real.sinh_pos_iff.mpr (mul_pos hαm hz'.1)
    have hsh2 : 0 < Real.sinh (αm * (1 - z')) := Real.sinh_pos_iff.mpr (mul_pos hαm (by linarith [hz'.2]))
    have hAterm : (A / Real.sinh αm) * Real.sinh (αm * z') < 0 :=
      mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hA_neg hsh_m) hsh1
    have h1 : 0 < cR * Real.sinh (αm * (1 - z')) := by linarith
    exact pos_of_mul_pos_left h1 hsh2.le
  have hv_smono_L : StrictMonoOn v (Icc 0 z') := by
    intro x₁ hx₁ x₂ hx₂ h12
    rw [hv_left x₁ hx₁.2, hv_left x₂ hx₂.2]
    have h1 := Real.sinh_strictMono (show αm * x₁ < αm * x₂ by nlinarith)
    have h2 := Real.sinh_strictMono (show αm * (1 - x₂) < αm * (1 - x₁) by nlinarith)
    have hBneg : B / Real.sinh αm < 0 := div_neg_of_neg_of_pos hB_neg hsh_m
    nlinarith
  have hv_santi_R : StrictAntiOn v (Icc z' 1) := by
    intro x₁ hx₁ x₂ hx₂ h12
    rw [hv_right x₁ hx₁.1, hv_right x₂ hx₂.1]
    have h1 := Real.sinh_strictMono (show αm * x₁ < αm * x₂ by nlinarith)
    have h2 := Real.sinh_strictMono (show αm * (1 - x₂) < αm * (1 - x₁) by nlinarith)
    have hAneg : A / Real.sinh αm < 0 := div_neg_of_neg_of_pos hA_neg hsh_m
    nlinarith
  obtain ⟨zL, hzL_mem, hzL_zero⟩ := intermediate_value_Icc hz'.1.le
    hv_cont.continuousOn (show (0 : ℝ) ∈ Icc (v 0) (v z') by rw [hv0]; exact ⟨hB_neg.le, hv_z'_pos.le⟩)
  have hzL_open : zL ∈ Ioo (0 : ℝ) z' := by
    refine ⟨lt_of_le_of_ne hzL_mem.1 ?_, lt_of_le_of_ne hzL_mem.2 ?_⟩
    · rintro rfl; linarith [hv0]
    · rintro rfl; linarith
  obtain ⟨zR, hzR_mem, hzR_zero⟩ := intermediate_value_Icc' hz'.2.le
    hv_cont.continuousOn (show (0 : ℝ) ∈ Icc (v 1) (v z') by rw [hv1]; exact ⟨hA_neg.le, hv_z'_pos.le⟩)
  have hzR_open : zR ∈ Ioo z' 1 := by
    refine ⟨lt_of_le_of_ne hzR_mem.1 ?_, lt_of_le_of_ne hzR_mem.2 ?_⟩
    · rintro rfl; linarith
    · rintro rfl; linarith [hv1]
  have hw_L : ∀ x ∈ Ioc (0 : ℝ) zL, 0 < w x :=
    hForwardPos zL ⟨hzL_open.1, le_trans hzL_open.2.le hz'.2.le⟩ fun x hx => by
      rw [← hzL_zero]; exact hv_smono_L.monotoneOn ⟨hx.1, le_trans hx.2 hzL_open.2.le⟩ hzL_mem hx.2
  have hw_R : ∀ x ∈ Ico zR 1, 0 < w x :=
    hBackwardPos zR ⟨le_trans hz'.1.le hzR_open.1.le, hzR_open.2⟩ fun x hx => by
      rw [← hzR_zero]; exact hv_santi_R.antitoneOn hzR_mem ⟨le_trans hzR_open.1.le hx.1, hx.2⟩ hx.1
  -- Step 5: On `[zL, zR]`, `v ≥ 0` and `w(zL) > 0, w(zR) > 0`, so compare with positive barrier
  -- `m * (sinh(αp(x - zL)) + sinh(αp(zR - x))) / sinh(αp(zR - zL))` via `elliptic_min_principle_1d`!
  have hw_mid : ∀ x ∈ Icc zL zR, 0 < w x := by
    have hzL_lt_zR : zL < zR := lt_trans hzL_open.2 hzR_open.1
    have hw_zL : 0 < w zL := hw_L zL ⟨hzL_open.1, le_rfl⟩
    have hw_zR : 0 < w zR := hw_R zR ⟨le_rfl, hzR_open.2⟩
    set m := min (w zL) (w zR)
    have hm_pos : 0 < m := lt_min hw_zL hw_zR
    have hshD : 0 < Real.sinh (αp * (zR - zL)) := Real.sinh_pos_iff.mpr (mul_pos hαp (sub_pos.mpr hzL_lt_zR))
    let bar : ℝ → ℝ := fun x =>
      m * (Real.sinh (αp * (x - zL)) + Real.sinh (αp * (zR - x))) / Real.sinh (αp * (zR - zL))
    have hbar_d1 : ∀ x, HasDerivAt bar
        (m * (Real.cosh (αp * (x - zL)) * αp - Real.cosh (αp * (zR - x)) * αp) /
          Real.sinh (αp * (zR - zL))) x := fun x => by
      have hlin1 : HasDerivAt (fun t : ℝ => αp * (t - zL)) αp x := by
        simpa using ((hasDerivAt_id x).sub_const zL).const_mul αp
      have h0 : HasDerivAt (fun t : ℝ => zR - t) (-1) x := by simpa using (hasDerivAt_id x).const_sub zR
      have hlin2 : HasDerivAt (fun t : ℝ => αp * (zR - t)) (-αp) x := by
        convert h0.const_mul αp using 1; ring
      have h1 : HasDerivAt (fun t => Real.sinh (αp * (t - zL))) (Real.cosh (αp * (x - zL)) * αp) x := by
        simpa [Function.comp_def] using (Real.hasDerivAt_sinh (αp * (x - zL))).comp x hlin1
      have h2 : HasDerivAt (fun t => Real.sinh (αp * (zR - t))) (Real.cosh (αp * (zR - x)) * (-αp)) x := by
        simpa [Function.comp_def] using (Real.hasDerivAt_sinh (αp * (zR - x))).comp x hlin2
      convert ((h1.add h2).const_mul m).div_const (Real.sinh (αp * (zR - zL))) using 1; ring
    have hbar_d2 : ∀ x, HasDerivAt (deriv bar) (αp ^ 2 * bar x) x := fun x => by
      have heq : deriv bar = fun t =>
          m * (Real.cosh (αp * (t - zL)) * αp - Real.cosh (αp * (zR - t)) * αp) /
            Real.sinh (αp * (zR - zL)) := funext fun t => (hbar_d1 t).deriv
      rw [heq]
      have hlin1 : HasDerivAt (fun t : ℝ => αp * (t - zL)) αp x := by
        simpa using ((hasDerivAt_id x).sub_const zL).const_mul αp
      have h0 : HasDerivAt (fun t : ℝ => zR - t) (-1) x := by simpa using (hasDerivAt_id x).const_sub zR
      have hlin2 : HasDerivAt (fun t : ℝ => αp * (zR - t)) (-αp) x := by
        convert h0.const_mul αp using 1; ring
      have h1 : HasDerivAt (fun t => Real.cosh (αp * (t - zL)) * αp) (Real.sinh (αp * (x - zL)) * αp * αp) x := by
        simpa [Function.comp_def] using ((Real.hasDerivAt_cosh (αp * (x - zL))).comp x hlin1).mul_const αp
      have h2 : HasDerivAt (fun t => Real.cosh (αp * (zR - t)) * αp) (Real.sinh (αp * (zR - x)) * (-αp) * αp) x := by
        simpa [Function.comp_def] using ((Real.hasDerivAt_cosh (αp * (zR - x))).comp x hlin2).mul_const αp
      convert ((h1.sub h2).const_mul m).div_const (Real.sinh (αp * (zR - zL))) using 1
      dsimp [bar]; ring
    have hdiff_nn : ∀ x ∈ Icc zL zR, 0 ≤ w x - bar x := by
      apply elliptic_min_principle_1d hzL_lt_zR (sq_pos_of_pos hαp)
      · exact fun x _ => ((hw_d1 x).sub (hbar_d1 x)).continuousAt.continuousWithinAt
      · exact fun x _ => ((hw_d1 x).sub (hbar_d1 x)).differentiableAt
      · intro x _
        have heq : deriv (fun t => w t - bar t) = fun t => deriv w t - deriv bar t :=
          funext fun t => by rw [((hw_d1 t).fun_sub (hbar_d1 t)).deriv, (hw_d1 t).deriv, (hbar_d1 t).deriv]
        rw [heq]; exact ((hw_d2 x).fun_sub (hbar_d2 x)).differentiableAt
      · have hbL : bar zL = m := by
          dsimp [bar]; simp [sub_self, Real.sinh_zero]; field_simp [hshD.ne']
        rw [hbL]; linarith [min_le_left (w zL) (w zR)]
      · have hbR : bar zR = m := by
          dsimp [bar]; simp [sub_self, Real.sinh_zero]; field_simp [hshD.ne']
        rw [hbR]; linarith [min_le_right (w zL) (w zR)]
      · intro x hx
        have heq : deriv (fun t => w t - bar t) = fun t => deriv w t - deriv bar t :=
          funext fun t => by rw [((hw_d1 t).fun_sub (hbar_d1 t)).deriv, (hw_d1 t).deriv, (hbar_d1 t).deriv]
        rw [heq, ((hw_d2 x).fun_sub (hbar_d2 x)).deriv]
        have hv_nn : 0 ≤ v x := by
          by_cases hxz : x ≤ z'
          · rw [← hzL_zero]; exact hv_smono_L.monotoneOn hzL_mem ⟨le_trans hzL_open.1.le hx.1.le, hxz⟩ hx.1.le
          · push Not at hxz
            rw [← hzR_zero]; exact hv_santi_R.antitoneOn ⟨hxz.le, le_trans hx.2.le hzR_open.2.le⟩ hzR_mem hx.2.le
        linarith
    intro x hx
    have hbar_pos : 0 < bar x := by
      dsimp [bar]
      have h1 : 0 ≤ Real.sinh (αp * (x - zL)) := Real.sinh_nonneg_iff.mpr (mul_nonneg hαp.le (by linarith [hx.1]))
      have h2 : 0 ≤ Real.sinh (αp * (zR - x)) := Real.sinh_nonneg_iff.mpr (mul_nonneg hαp.le (by linarith [hx.2]))
      have hsum_pos : 0 < Real.sinh (αp * (x - zL)) + Real.sinh (αp * (zR - x)) := by
        by_cases hxl : x = zL
        · subst hxl; simp only [sub_self, mul_zero, Real.sinh_zero, zero_add]; exact hshD
        · have hxgt : zL < x := lt_of_le_of_ne hx.1 (Ne.symm hxl)
          have : 0 < Real.sinh (αp * (x - zL)) := Real.sinh_pos_iff.mpr (mul_pos hαp (sub_pos.mpr hxgt))
          linarith
      exact div_pos (mul_pos hm_pos hsum_pos) hshD
    linarith [hdiff_nn x hx]
  have hw_pos : 0 < w z := by
    by_cases h1 : z ≤ zL
    · exact hw_L z ⟨hz.1, h1⟩
    · by_cases h2 : z ≤ zR
      · exact hw_mid z ⟨le_of_not_ge h1, h2⟩
      · exact hw_R z ⟨le_of_not_ge h2, hz.2⟩
  exact ⟨hw0, hw1, hw'_0, hw'_1, hw_pos, hlt_FS⟩

end LiquidMetalMHD
