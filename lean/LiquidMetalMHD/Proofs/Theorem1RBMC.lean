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

end LiquidMetalMHD
