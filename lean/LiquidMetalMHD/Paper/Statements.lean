-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LiquidMetalMHD.Defs
public import LiquidMetalMHD.Witnesses
public import LiquidMetalMHD.Proofs.AnalyticFoundations
public import LiquidMetalMHD.Proofs.Lemma21PrimalDual
public import LiquidMetalMHD.Proofs.Theorem1RBMC
public import LiquidMetalMHD.Proofs.Theorem2Duct
public import LiquidMetalMHD.Proofs.Theorem3Friction
public import LiquidMetalMHD.Proofs.Theorem4TwoD
public import LiquidMetalMHD.Proofs.Theorem5Obstacle

/-!
# LiquidMetalMHD.Paper.Statements — Compared Main Statements of the paper (Version 1, v2 release)

Export surface for the 46 compared statements (19 standalone declarations, 27 conditional
reductions) drawn from Lemma 2.1, Remark 1.1, and Theorems 1–5 of version 1 of the paper.
Theorems 1–5 remain unproved in their full PDE paper form. Only Lean's three standard kernel
axioms are used (zero custom axioms); governing PDE balances and paper-derived intermediate
estimates enter as explicit hypotheses and structure fields (see `README.md`, `WHAT_TO_READ.md`,
`CLAIM_MAP.tsv`).
-/

@[expose] public section

noncomputable section

namespace LiquidMetalMHD.Paper

open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace BigOperators

/-! ## Analytic Foundations (`EXT-1` on `C¹`, `EXT-8` Bessel Zero) -/

/-- **Sharp 1D Dirichlet Poincaré inequality (`EXT-1` on `C¹`):** for `a < b` and `C¹` complex
`f : ℝ → ℂ` on `[a, b]` vanishing at `a` and `b`,
`(π / (b - a))² ∫_a^b ‖f z‖² dz ≤ ∫_a^b ‖f' z‖² dz`. -/
theorem poincare_1d_dirichlet {a b : ℝ} (hab : a < b) {f f' : ℝ → ℂ}
    (hf : ∀ z ∈ Icc a b, HasDerivAt f (f' z) z)
    (hf'_cont : ContinuousOn f' (Icc a b))
    (hfa : f a = 0) (hfb : f b = 0) :
    (Real.pi / (b - a)) ^ 2 * (∫ z in a..b, ‖f z‖ ^ 2) ≤ ∫ z in a..b, ‖f' z‖ ^ 2 :=
  poincare_1d_dirichlet_complex hab hf hf'_cont hfa hfb

/-- **Tight certified first positive zero of `J₀` (`EXT-8`):** proves `0 < J₀(x)` on
`[0, 2.40482555]`, `J₀(2.40482556) < 0`, existence of a zero in `(2.40482555, 2.40482556)`, and
that every first positive zero `j01` of `besselJ0` lies in `(2.40482555, 2.40482556)` with
`1.44579648 < j01² / 4 < 1.44579650` (2D disk Dirichlet eigenvalue identification remains external). -/
theorem bessel_j0_first_zero :
    ((∀ x ∈ Icc (0 : ℝ) 2.40482555, 0 < besselJ0 x) ∧ besselJ0 (2.40482556 : ℝ) < 0 ∧
      ∃ j01 ∈ Ioo (2.40482555 : ℝ) 2.40482556,
        besselJ0 j01 = 0 ∧ (1.44579648 : ℝ) < j01 ^ 2 / 4 ∧ j01 ^ 2 / 4 < 1.44579650) ∧
    (∀ j01 : ℝ, 0 < j01 → besselJ0 j01 = 0 →
      (∀ x ∈ Ioo (0 : ℝ) j01, besselJ0 x ≠ 0) →
      j01 ∈ Ioo (2.40482555 : ℝ) 2.40482556 ∧
      (1.44579648 : ℝ) < j01 ^ 2 / 4 ∧ j01 ^ 2 / 4 < 1.44579650) :=
  ⟨besselJ0_first_zero_bracket_tight, fun _ hp hz hm => besselJ0_first_zero_bounds hp hz hm⟩

/-! ## Lemma 2.1 (`lem:primal_dual`) -/

/-- **Lemma 2.1:** Abstract coercive Hilbert-space Lax–Milgram, Thomson dual, Legendre wall
conjugate, and wall-free Cauchy–Schwarz floor on `PrimalDualSystem H L` (PDE quotient,
`L² ∩ L^{6/5}`, and paired wall-current bounds not formalized). -/
theorem lemma_2_1 {H L : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    (S : PrimalDualSystem H L) (E_star : L) :
    ∃! η_min : H,
      let J_min := E_star - S.G η_min
      S.J_tot E_star = S.primalObj E_star η_min ∧
      (∀ η : H, S.primalObj E_star η_min ≤ S.primalObj E_star η) ∧
      (∀ δη : H, ⟪J_min, S.G δη⟫ = S.B_wall η_min δη) ∧
      S.IsAdmissibleCurrent J_min ∧
      S.W_wall_conj J_min = S.W_wall η_min ∧
      (∀ J_t : L, S.IsAdmissibleCurrent J_t → S.dualObj E_star J_t ≤ S.J_tot E_star) ∧
      S.dualObj E_star J_min = S.J_tot E_star ∧
      (∀ J_t : L, S.IsWallFreeCurrent J_t →
        S.W_wall_conj J_t = 0 ∧ ⟪J_t, E_star⟫ ^ 2 ≤ S.J_tot E_star * ‖J_t‖ ^ 2) :=
  lemma_2_1_primal_dual S E_star

/-- **Lemma 2.1 (Convexity):** `E_* ↦ J_tot(E_*)` is convex on `L` for any `PrimalDualSystem H L`
(weak lower semicontinuity of total dissipation in `u` is not formalized). -/
theorem lemma_2_1_convex {H L : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    (S : PrimalDualSystem H L) :
    ConvexOn ℝ Set.univ S.J_tot :=
  lemma_2_1_J_tot_convex S

/-! ## Theorem 1 (`thm:rbmc`) — Heat Transport in Magnetoconvection -/

/-- **Theorem 1(a)(i):** Pointwise complex unimodular-gauge derivative identity and norm equality
for differentiable `w_hat` at `cos θ ≠ 0` (see `theorem_1_a_i_integrated` for the integrated
`π² cos² θ` modal Poincaré floor on `C¹` modes). -/
theorem theorem_1_a_i {kx θ z : ℝ} {w_hat : ℝ → ℂ} {w' : ℂ}
    (hθ : Real.cos θ ≠ 0) (hw : HasDerivAt w_hat w' z) :
    let wtilde := unimodularGauge kx θ w_hat
    let wtilde' := Complex.exp (Complex.I * ((kx * Real.tan θ * z : ℝ) : ℂ)) *
      (w' + Complex.I * ((kx * Real.tan θ : ℝ) : ℂ) * w_hat z)
    HasDerivAt wtilde wtilde' z ∧
    ((Real.cos θ : ℂ) * w' + Complex.I * ((kx * Real.sin θ : ℝ) : ℂ) * w_hat z) =
      (Real.cos θ : ℂ) * Complex.exp (-(Complex.I * ((kx * Real.tan θ * z : ℝ) : ℂ))) * wtilde' ∧
    ‖(Real.cos θ : ℂ) * w' + Complex.I * ((kx * Real.sin θ : ℝ) : ℂ) * w_hat z‖ ^ 2 =
      Real.cos θ ^ 2 * ‖wtilde'‖ ^ 2 :=
  theorem1_part_a_i_unimodular_identity hθ hw

/-- **Theorem 1(a)(i) (Integrated `C¹` modal Poincaré floor):** For `θ ∈ [0, π/2)` and any `C¹`
complex mode `w_hat` on `[0, 1]` vanishing at `0, 1`, proves the integrated unimodular identity
and sharp `π² cos² θ` lower bound (3D Fourier–Thomson Joule lower bound not formalized). -/
theorem theorem_1_a_i_integrated {kx θ : ℝ} (hθ : θ ∈ Ico 0 (Real.pi / 2))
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
        ‖(Real.cos θ : ℂ) * w' z + Complex.I * ((kx * Real.sin θ : ℝ) : ℂ) * w_hat z‖ ^ 2 :=
  theorem1_part_a_i_integrated_modal_floor hθ hw hw'_cont hw0 hw1

/-- **Theorem 1(a)(ii):** Pointwise 2D roll cancellation `j = 0` at `θ = π/2` and, for `L_x > 0`,
`Q ≥ 0`, existence of `δ_x ∈ (0, L_x/2]` achieving `8/L_x² + (4/√3)(√Q/L_x)` (no `Ra_c` bound,
optimality, or `O(Q^{3/4})` escape). -/
theorem theorem_1_a_ii_escape_and_insulating {L_x Q dψ_dy dψ_dz : ℝ}
    (hLx : 0 < L_x) (hQ : 0 ≤ Q) :
    (let u : Vec3 := WithLp.toLp 2 ![0, dψ_dz, -dψ_dy]
     let gradψ : Vec3 := WithLp.toLp 2 ![0, dψ_dy, dψ_dz]
     cross3 u exVec = -gradψ ∧ -(-gradψ) + cross3 u exVec = 0) ∧
    (∃ δ_x ∈ Ioc (0 : ℝ) (L_x / 2),
      2 / (L_x * δ_x) + 2 * Q * δ_x / (3 * L_x) ≤
        8 / L_x ^ 2 + (4 / Real.sqrt 3) * (Real.sqrt Q / L_x)) :=
  ⟨theorem1_part_a_ii_horizontal_roll_escape dψ_dy dψ_dz,
   theorem1_part_a_ii_box_insulating_opt hLx hQ⟩

/-- **Theorem 1(a)(ii) (conditional):** Given `hJ_floor`, `hT_floor`, and finished `hVisc_floor`,
proves the combined modal lower bound (`Ra_c` and cases A–C not formalized). -/
theorem theorem_1_a_ii_conducting_restoration {ι : Type*}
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
      gradT2 * (gradU2 + Q * J_u) :=
  theorem1_part_a_ii_box_conducting_lb hLx hQ kx ky w2 t2 hkx hw2 ht2 hSumJ hSumT hSumWT
    hJ_floor hT_floor hVisc_floor

/-- **Theorem 1(a)(iii) (conditional):** Takes `M : RBMCModalBalance` and `hSub` to conclude
`Ra_c^FS(0) = (27/4) π⁴` and `M.Nu = 1` (separate unconditional onset proof is `Ra_c_FS_zero`). -/
theorem theorem_1_a_iii {ι : Type*} (M : RBMCModalBalance ι)
    (hSub : M.Ra ≤ Ra_c_FS (Q_eff M.Q M.θ)) :
    Ra_c_FS 0 = (27 / 4 : ℝ) * Real.pi ^ 4 ∧ M.Nu = 1 :=
  ⟨Ra_c_FS_zero, theorem1_part_a_iii_conduction_lockout M hSub⟩

/-- **Theorem 1(a)(iv) (conditional):** Given evaluated `hSpec` for all `n ≥ 1`, proves the
uniform `Ra` barrier and `δ` bound (`𝒬_{τ,b}` and `Nu_bound` not formalized). -/
theorem theorem_1_a_iv {Ra b Qeff δ M L_y : ℝ}
    (hRa : 0 < Ra) (hb : b ∈ Ioc (0 : ℝ) (1 / 2)) (hQeff : 0 ≤ Qeff)
    (hδ : δ ∈ Ioc (0 : ℝ) (1 / 2)) (hLy : 0 < L_y) (hM : (2 * δ)⁻¹ ≤ M)
    (hSpec : ∀ n : ℕ, 1 ≤ n →
      let k := 2 * Real.pi * (n : ℝ) / L_y
      let k0sq := 4 * Real.pi ^ 2 / (3 * δ ^ 2)
      M ^ 2 ≤ (b / Ra) * (k0sq + k ^ 2) * (k ^ 2 + 2 * k0sq + 3 * k0sq ^ 2 / k ^ 2 + k0sq * Qeff / k ^ 2)) :
    (δ ≤ L_y / Real.sqrt 3 →
      Ra ≤ (32 / 3 : ℝ) * Real.pi ^ 2 * b * (Qeff + 45 * Real.pi ^ 2 / (2 * δ ^ 2))) ∧
    Ra ≤ (32 / 3 : ℝ) * Real.pi ^ 2 * b * (Qeff + 45 * Real.pi ^ 2 / (2 * δ ^ 2) + 18 * Real.pi ^ 2 / L_y ^ 4) ∧
    ((64 / 3 : ℝ) * Real.pi ^ 2 * b * (Qeff + 18 * Real.pi ^ 2 / L_y ^ 4) ≤ Ra →
      δ ≤ Real.sqrt (480 * Real.pi ^ 4 * b) * Ra ^ (-(1 : ℝ) / 2)) :=
  theorem1_part_a_iv_quadratic_barrier hRa hb hQeff hδ hLy hM hSpec

/-- **Theorem 1(b)(i) (conditional):** Given `hLockout` and `hBL`, chooses `δ` to prove the
vertical-field Nusselt ceiling and supercritical branch selection. -/
theorem theorem_1_b_i {Ra Q Nu : ℝ} (hRa : 0 < Ra) (hQ : 0 < Q) (hNu : 1 ≤ Nu)
    (hLockout : Ra ≤ Ra_c_FS Q → Nu = 1)
    (hBL : ∀ δ ∈ Ioc (0 : ℝ) 1,
      Nu ≤ 1 / δ + (Ra * δ ^ ((3 : ℝ) / 2) / (2 * Real.sqrt 15 * Q ^ ((3 : ℝ) / 4))) * Nu) :
    Nu ≤ max 1 ((2 / (15 : ℝ) ^ ((1 : ℝ) / 3)) * Ra ^ ((2 : ℝ) / 3) * Q ^ (-(1 : ℝ) / 2)) ∧
    (Ra_c_FS Q < Ra →
      Nu ≤ (2 / (15 : ℝ) ^ ((1 : ℝ) / 3)) * Ra ^ ((2 : ℝ) / 3) * Q ^ (-(1 : ℝ) / 2)) :=
  theorem1_part_b_i_vertical_ceiling hRa hQ hNu hLockout hBL

/-- **Theorem 1(b)(i):** For `0 < αm < αp`, proves `0 < M₀₁ < M₀₀` and `0 ≤ M₀₀ h_B(z') - M₀₁ h_B(1-z')`
on `[0, 1]` (see `theorem_1_b_i_strict_green_comparison` for the full `0 < G_NS < G_FS` proof). -/
theorem theorem_1_b_i_green_comparison {αp αm : ℝ} (hαm : 0 < αm) (hlt : αm < αp) :
    0 < greenM01 αp αm ∧ greenM01 αp αm < greenM00 αp αm ∧
    ∀ z' ∈ Icc (0 : ℝ) 1,
      0 ≤ greenM00 αp αm * hB αp αm z' - greenM01 αp αm * hB αp αm (1 - z') :=
  ⟨(green_matrix_order hαm hlt).1, (green_matrix_order hαm hlt).2, green_phi_nonneg hαm hlt⟩

/-- **Theorem 1(b)(i) (Strict pointwise comparison `0 < G_NS < G_FS` for closed formulas):**
For `0 < αm < αp` and `(z, z') ∈ (0, 1)²`, proves exact clamped BCs `G_NS = ∂_z G_NS = 0` at
`z = 0, 1` and strict pointwise comparison `0 < G_NS(z, z') < G_FS(z, z')` for the closed
formulas (that they invert the fourth-order operator as Green's functions and PDE poloidal
inversion to `hBL` are not proved in Lean). -/
theorem theorem_1_b_i_strict_green_comparison {αp αm : ℝ} (hαm : 0 < αm) (hlt : αm < αp)
    {z z' : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (hz' : z' ∈ Ioo (0 : ℝ) 1) :
    greenNS αp αm 0 z' = 0 ∧ greenNS αp αm 1 z' = 0 ∧
    HasDerivAt (fun x => greenNS αp αm x z') 0 0 ∧
    HasDerivAt (fun x => greenNS αp αm x z') 0 1 ∧
    0 < greenNS αp αm z z' ∧ greenNS αp αm z z' < greenFS αp αm z z' :=
  theorem1_part_b_i_strict_green_comparison hαm hlt hz hz'

/-- **Remark 1.1 (`rem:two_ceilings`):** Exact crossover between the `Pr = ∞` vertical ceiling
`(2 / 15^{1/3}) Ra^{2/3} Q^{-1/2}` and oblique ceiling `1 + (√2 / π^{5/2}) Ra Q^{-3/4}`:
the oblique ceiling is strictly smaller for `1.66 ≤ Ra Q^{-3/4} ≤ 971`, and the vertical
ceiling is strictly smaller for `972 ≤ Ra Q^{-3/4}`. -/
theorem remark_1_1_crossover {Ra Q : ℝ} (hRa : 0 < Ra) (hQ : 0 < Q) :
    let x := Ra * Q ^ (-(3 : ℝ) / 4)
    let C_vert := (2 / (15 : ℝ) ^ ((1 : ℝ) / 3)) * Ra ^ ((2 : ℝ) / 3) * Q ^ (-(1 : ℝ) / 2)
    let C_obliq := 1 + (Real.sqrt 2 / Real.pi ^ ((5 : ℝ) / 2)) * Ra * Q ^ (-(3 : ℝ) / 4)
    ((1.66 : ℝ) ≤ x → x ≤ 971 → C_obliq < C_vert) ∧
    ((972 : ℝ) ≤ x → C_vert < C_obliq) :=
  remark_1_1_two_ceilings_crossover hRa hQ

/-- **Theorem 1(b)(ii) (conditional):** Given `hBg`, chooses `δ` to prove the oblique-tilt ceiling. -/
theorem theorem_1_b_ii {Ra Q θ Nu : ℝ}
    (hRa : 0 < Ra) (hQ : 0 < Q) (hθ : θ ∈ Ico 0 (Real.pi / 2))
    (hBg : ∀ δ ∈ Ioc (0 : ℝ) (1 / 2),
      2 * Real.sqrt 2 * δ * Ra / (Real.pi ^ ((5 : ℝ) / 2) * (Q_eff Q θ) ^ ((3 : ℝ) / 4)) ≤ 1 →
      Nu - 1 ≤ 1 / (2 * δ) - 1) :
    Nu - 1 ≤ (Real.sqrt 2 / Real.pi ^ ((5 : ℝ) / 2)) * Ra * (Q_eff Q θ) ^ (-(3 : ℝ) / 4) :=
  theorem1_part_b_ii_oblique_ceiling hRa hQ hθ hBg

/-- **Theorem 1(b)(ii) (conditional modal):** Bounded-operator Heinz–Löwner estimate on
`ObliquePoloidalMode H` (arbitrary `ψ_δ, θ_b`, assumed `hFormDom, hBL, hGlob`; not linked to `hBg`). -/
theorem theorem_1_b_ii_modal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (M : ObliquePoloidalMode H) :
    (M.Ra * M.k ^ 2 / M.δ) * |⟪M.ψ_δ, M.A_inv M.θ_b⟫| ≤
      (2 * Real.sqrt 2 * M.δ * M.Ra / (Real.pi ^ ((5 : ℝ) / 2) * M.Qeff ^ ((3 : ℝ) / 4))) * M.E_k :=
  theorem1_part_b_ii_modal_estimate M

/-- **Theorem 1(c) (conditional):** Given `hLockout` and `hSplit` for positive `C3, CS, vol`,
proves the finite-`Pr` Nusselt ceiling (flow conditions stand behind `hSplit`). -/
theorem theorem_1_c {Ra Pr Q Nu C3 CS vol : ℝ}
    (hRa : 0 < Ra) (hPr : 0 < Pr) (hQ : 0 < Q) (hNu : 1 ≤ Nu)
    (hC3 : 0 < C3) (hCS : 0 < CS) (hvol : 0 < vol)
    (hPr_ge : C_fin C3 CS vol * Ra * Q ^ (-(1 : ℝ) / 4) ≤ Pr)
    (hLockout : Ra ≤ Ra_c_FS Q → Nu = 1)
    (hSplit : ∀ δ ∈ Ioc (0 : ℝ) 1,
      Nu ≤ 1 / δ + (Ra * δ ^ ((3 : ℝ) / 2) / (2 * Real.sqrt 15 * Q ^ ((3 : ℝ) / 4))) * Nu +
        (C_fin C3 CS vol / 4) * (Ra / (Pr * Q ^ ((1 : ℝ) / 4))) * Nu) :
    Nu ≤ max 1 ((2 ^ ((5 : ℝ) / 3) / (15 : ℝ) ^ ((1 : ℝ) / 3)) * Ra ^ ((2 : ℝ) / 3) * Q ^ (-(1 : ℝ) / 2)) :=
  theorem1_part_c_finite_pr hRa hPr hQ hNu hC3 hCS hvol hPr_ge hLockout hSplit

/-! ## Theorem 2 (`thm:duct`) — Pressure Loss in Ducts, Fringing Fields, and Hunt Jets -/

/-- **Theorem 2(a) (conditional):** Trajectory-averaged duct resistance floor (no Jensen step)
given `hEnergy`, plus supplied-minimizer normalization (minimizer existence and equalities omitted). -/
theorem theorem_2_a {X : Type*} [Nonempty X]
    {Q_vol R_NS D_avg : ℝ} (hQ : 0 < Q_vol)
    (D_fun : X → ℝ) (hD_nn : ∀ x, 0 ≤ D_fun x)
    (u : ℝ → X) (T : ℕ → ℝ) (hT : ∀ k, 0 < T k)
    (hInt : ∀ k, IntegrableOn (fun t => D_fun (u t)) (Ioc 0 (T k)) volume)
    (hAvg : Tendsto (fun k => (∫ t in Ioc 0 (T k), D_fun (u t)) / T k) atTop (nhds D_avg))
    (hEnergy : D_avg ≤ R_NS * Q_vol ^ 2) :
    let R_Stokes := sInf (Set.range D_fun) / Q_vol ^ 2
    R_Stokes * Q_vol ^ 2 ≤ D_avg ∧ D_avg ≤ R_NS * Q_vol ^ 2 ∧ R_Stokes ≤ R_NS ∧
    (∀ x_star : X, D_fun x_star = sInf (Set.range D_fun) →
      D_fun x_star / Q_vol ^ 2 = R_Stokes) :=
  theorem2_part_a_resistance_floor hQ D_fun hD_nn u T hT hInt hAvg hEnergy

/-- **Theorem 2(b):** Abstract infimum order preservation, concavity, and endpoint bracket for
pointwise ordered/affine `D_wall` on one common `X` (see `theorem_2_b_primal_dual` for the
direct Lemma 2.1 `PrimalDualSystem` derivation without assuming `D_tot` is affine). -/
theorem theorem_2_b {X C : Type*} [Nonempty X]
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
      R c_ins ≤ R c ∧ R c ≤ R c_perf) :=
  theorem2_part_b_loewner_concavity hQ D_wall hD_nn

/-- **Theorem 2(b) (Direct Lemma 2.1 `PrimalDualSystem` derivation):** Derives conductance
monotonicity, concavity, and insulating/perfect endpoint bracket of
`R(c) = Q_vol⁻² inf_u (D_visc u + (S c).J_tot (E_star u))` directly from `W_wall` without
assuming `D_tot` is affine in `c` (PDE perfect-wall trace space not modeled). -/
theorem theorem_2_b_primal_dual {H L X C : Type*}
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
      R c_ins ≤ R c ∧ R c ≤ R c_perf) :=
  theorem2_part_b_from_primalDual hQ G S hG D_visc hDv E_star

/-- **Theorem 2(c)(i) (Conditional insulating-wall fringing-field lower bound):** For positive
parameters/lengths, `δ ∈ (0, a]`, and nonnegative `D_visc, J_diss`, proves `eq:t2_fringe_ins`
given `hEnergy` and Step 2.3 dual split `hDualSplit` (see `theorem_2_c_i_high_Ha` for the
explicit `Ω(Ha^{3/2})` / `k_3D = Ω(Ha^{-1/2})` specialization). -/
theorem theorem_2_c_i
    {μ σ B0 U a b L_f L_0 L_eff δ ΔP_eff D_visc J_diss : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (hB0 : 0 < B0) (hU : 0 < U)
    (ha : 0 < a) (hb : 0 < b) (hLf : 0 < L_f) (hL0 : 0 < L_0) (hLeff : 0 < L_eff)
    (hδ : δ ∈ Ioc (0 : ℝ) a) (hDv : 0 ≤ D_visc) (hJd : 0 ≤ J_diss)
    (hEnergy : D_visc + J_diss ≤ (4 * a * b * U) * ΔP_eff)
    (hDualSplit :
      let N_J := 4 * b * (L_f / δ + 2 * Real.sqrt (a / δ) * Real.coth (L_0 / Real.sqrt (a * δ)))
      B0 * (4 * a * b * U) ≤
        Real.sqrt (N_J / σ) * Real.sqrt J_diss +
          B0 * Real.sqrt (b * δ ^ 3 / (5 * μ * L_eff)) * Real.sqrt D_visc) :
    let Ha := B0 * b * Real.sqrt (σ / μ)
    fringeInsulatingFloor σ B0 U a b Ha L_f L_0 L_eff δ ≤ ΔP_eff :=
  theorem2_part_c_i_fringing_insulating hμ hσ hB0 hU ha hb hLf hL0 hLeff hδ hDv hJd hEnergy hDualSplit

/-- **Theorem 2(c)(i) (Explicit `Ω(Ha^{3/2})` high-`Ha` specialization):** For
`Ha ≥ ((20/3) b² L_f L_eff)^{1/2} / a²`, choosing `δ = ((20/3) b² L_f L_eff)^{1/4} Ha^{-1/2} ∈ (0, a]`
proves `C_geom (μ U a / b²) Ha^{3/2} = C_geom (σ B₀² U a) Ha^{-1/2} ≤ fringeInsulatingFloor ...`
with explicit positive `C_geom`. -/
theorem theorem_2_c_i_high_Ha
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
      fringeInsulatingFloor σ B0 U a b Ha L_f L_0 L_eff δ :=
  theorem2_part_c_i_high_Ha_scaling hμ hσ hB0 hU ha hb hLf hL0 hLeff hHa_thr

/-- **Theorem 2(c)(ii) (Conditional thin conducting-sidewall fringing-field lower bound):**
For positive parameters/lengths and `c_S > 0`, proves `eq:t2_fringe_cond` given `hEnergy` and
Step 2.4 Thomson dual inequality `hThomson` (Walker-limit identification not stated separately). -/
theorem theorem_2_c_ii
    {σ B0 U a b c_S L_f L_0 ΔP_eff J_diss : ℝ}
    (hσ : 0 < σ) (hB0 : 0 < B0) (hU : 0 < U)
    (ha : 0 < a) (hb : 0 < b) (hcS : 0 < c_S) (hLf : 0 < L_f) (hL0 : 0 < L_0)
    (hEnergy : J_diss ≤ (4 * a * b * U) * ΔP_eff)
    (hThomson :
      (B0 * (4 * a * b * U)) ^ 2 ≤
        J_diss * ((4 * b / σ) * (L_f / (a * c_S) + (2 / Real.sqrt c_S) * Real.coth (L_0 / (a * Real.sqrt c_S))))) :
    fringeConductingFloor σ B0 U a c_S L_f L_0 ≤ ΔP_eff :=
  theorem2_part_c_ii_fringing_conducting hσ hB0 hU ha hb hcS hLf hL0 hEnergy hThomson

/-- **Theorem 2(d)(i) (Conditional Hunt-jet primal ceiling and certified `C₁, C₂`):**
For `μ, a, b > 0` and `Ha ≥ √(504/13) (b/a)²`, proves `eq:t2_hunt_primal` and certifies
`C₁ ≤ 0.9269`, `C₂ ≤ 0.3607` given Step 2.5 trial-flow bound `hTrial`. -/
theorem theorem_2_d_i {μ Q_vol a b Ha D_Hunt : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (hb : 0 < b)
    (hHa_thr : (504 / 13 : ℝ) ^ ((1 : ℝ) / 2) * (b / a) ^ 2 ≤ Ha)
    (hTrial : ∀ δ ∈ Ioc (0 : ℝ) a,
      D_Hunt ≤ μ * Q_vol ^ 2 *
        (18 / (5 * b * δ ^ 3) + 9 / (10 * b ^ 3 * δ) + 39 * Ha ^ 2 * δ / (140 * b ^ 5))) :
    D_Hunt ≤ (μ * Q_vol ^ 2 / b ^ 4) * (huntC1 * Ha ^ ((3 : ℝ) / 2) + huntC2 * Ha ^ ((1 : ℝ) / 2)) ∧
    huntC1 ≤ (0.9269 : ℝ) ∧ huntC2 ≤ (0.3607 : ℝ) :=
  ⟨theorem2_part_d_i_hunt_primal hμ ha hb hHa_thr hTrial,
   hunt_constants_certified.1, hunt_constants_certified.2.1⟩

/-- **Theorem 2(d)(ii) (conditional):** Sidewall flux and `L^∞`/`L²` overshoot given `hFluxSplit`,
`hDualCore`, `hInfBound`, `hL2Bound` (`Ha ≥ √(504/13)(b/a)²` stands behind `hDualCore`). -/
theorem theorem_2_d_ii
    {a b Ha Q_vol Δ uInf uL2Sq signedSidewallFlux coreFlux : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hHa : 0 < Ha) (hQ : 0 < Q_vol)
    (hΔ : Δ ∈ Ioc (0 : ℝ) a) (huInf : 0 ≤ uInf) (huL2 : 0 ≤ uL2Sq)
    (hFluxSplit : coreFlux + signedSidewallFlux = Q_vol)
    (hDualCore : |coreFlux| ≤ huntEta a b Ha Δ * Q_vol)
    (hInfBound : signedSidewallFlux ≤ (2 * b * Δ) * uInf)
    (hL2Bound : signedSidewallFlux ≤ Real.sqrt (4 * b * Δ / 3) * Real.sqrt uL2Sq) :
    let U := Q_vol / (4 * a * b)
    let uSqAvg := uL2Sq / (4 * a * b)
    (1 - huntEta a b Ha Δ) * Q_vol ≤ signedSidewallFlux ∧
    (2 * a / Δ) * max 0 (1 - huntEta a b Ha Δ) ≤ uInf / U ∧
    (3 * a / Δ) * (max 0 (1 - huntEta a b Ha Δ)) ^ 2 ≤ uSqAvg / U ^ 2 :=
  theorem2_part_d_ii_hunt_overshoot ha hb hHa hQ hΔ huInf huL2 hFluxSplit hDualCore hInfBound hL2Bound

/-- **Theorem 2(d)(ii) (arithmetic):** Pure-arithmetic strip `Δ = 8 b Ha^{-1/2}` certification
of `η(Δ) ≤ 1/2` and both overshoot prefactors for `Ha ≥ max(64(b/a)², 1600(a/b)²)`. -/
theorem theorem_2_d_ii_explicit_strip {a b Ha : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hHa : max (64 * (b / a) ^ 2) (1600 * (a / b) ^ 2) ≤ Ha) :
    let Δ := 8 * b * Ha ^ (-(1 : ℝ) / 2)
    Δ ∈ Ioc (0 : ℝ) a ∧
    huntEta a b Ha Δ ≤ 1 / 2 ∧
    (1 / 8 : ℝ) * (a / b) * Ha ^ ((1 : ℝ) / 2) ≤ (2 * a / Δ) * max 0 (1 - huntEta a b Ha Δ) ∧
    (3 / 32 : ℝ) * (a / b) * Ha ^ ((1 : ℝ) / 2) ≤
      (3 * a / Δ) * (max 0 (1 - huntEta a b Ha Δ)) ^ 2 :=
  hunt_explicit_strip_certified ha hb hHa

/-- **Theorem 2(d)(iii) (Conditional conducting-sidewall converse lower bound):** For
`σ, B₀, a, b, c_S > 0`, proves the conducting-sidewall dissipation lower bound given `hDual`
(giving an `Ha²` lower bound for fixed positive flux, geometry, viscosity, fluid conductivity,
and conductance ratio `c_S`). -/
theorem theorem_2_d_iii {σ B0 Q_vol a b c_S D_cond : ℝ}
    (hσ : 0 < σ) (hB0 : 0 < B0) (ha : 0 < a) (hb : 0 < b) (hcS : 0 < c_S)
    (hDual : (B0 * Q_vol) ^ 2 ≤ D_cond * ((4 * a * b + 4 * b ^ 3 / (3 * a * c_S)) / σ)) :
    huntConverseCoeff a b c_S * (σ * B0 ^ 2 * Q_vol ^ 2 / (4 * a * b)) ≤ D_cond :=
  theorem2_part_d_iii_conducting_converse hσ hB0 ha hb hcS hDual

/-! ## Theorem 3 (`thm:friction`) — Friction in the Turbulent Hartmann Channel -/

/-- **Theorem 3 (conditional):** Two-sided friction enclosure, item (i), global quadratic part
of item (ii) (`14.73(1-ϱ)_+²`), and pointwise `K > 0.89105` given `HartmannChannelFlow V`
(see `theorem_3_crossing_and_Kmin`, `theorem_3_item_ii_large_Ha`, `theorem_3_item_iii_high_Re_plateau`,
and `bessel_j0_first_zero` for the crossing `Ha_*`, `K_min`, large-`Ha` `3.87`, high-`Re`
plateau, and tight Bessel zero certifications). -/
theorem theorem_3 {V : Type*} [AddCommGroup V] [Module ℝ V] (F : HartmannChannelFlow V) :
    let ϱ := Re_E F.Λ₁ F.Ha / F.Re
    let K := hartmannK F.Λ₁ F.Re F.Ha
    f_lam F.Re F.Ha ≤ F.f_turb ∧
    F.f_turb ≤ f_lam F.Re F.Ha + (4 * Real.sqrt 2 / Real.pi ^ 2) * frictionPsi ϱ * (1 + 1 / (2 * K)) ^ 3 ∧
    (F.Re ≤ Re_E F.Λ₁ F.Ha → F.f_turb = f_lam F.Re F.Ha) ∧
    F.f_turb - f_lam F.Re F.Ha ≤ (14.73 : ℝ) * (max 0 (1 - ϱ)) ^ 2 ∧
    (0.89105 : ℝ) < K := by
  have h := theorem3_hartmann_friction_enclosure F
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hartmannK_ge_Kmin F.hHa F.hΛ₁_lo⟩

/-- **Theorem 3 (Unique crossing `Ha_*` and global minimum `K_min`):** For any
`Λ₁ ∈ (1.44579648, 1.44579650)` (certified for `j01²/4` by `bessel_j0_first_zero`, separate
from the wider `HartmannChannelFlow` field), proves a unique crossing `Ha_* ≥ 0` over all
`Ha' ≥ 0` lying in `(1.3900794, 1.3900795)`, strict global minimization of `Re_E` at `Ha_*`,
`0.8910524 ≤ (6 √2 / π²) Re_E Λ₁ Ha_*`, and global lower bound on `hartmannK Λ₁ Re Ha`. -/
theorem theorem_3_crossing_and_Kmin {Λ₁ : ℝ}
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
        (6 * Real.sqrt 2 / Real.pi ^ 2) * Re_E Λ₁ Ha_star ≤ hartmannK Λ₁ Re Ha) :=
  hartmann_unique_crossing_and_Kmin hΛ₁_lo hΛ₁_hi

/-- **Theorem 3 Item (ii) (Conditional large-`Ha` bound `3.87 (1-ϱ)_+²` and `27 √2 / π²` upper bound):**
Proves `27 √2 / π² < 3.87` unconditionally, the explicit bound `f_turb - f_lam ≤ 3.87 (1 - ϱ)_+²`
for `Ha ≥ 3000`, and the `Ha → ∞` asymptotic upper bound with constant `27 √2 / π²` on
`HartmannChannelFlow V`. -/
theorem theorem_3_item_ii_large_Ha {V : Type*} [AddCommGroup V] [Module ℝ V] :
    (27 * Real.sqrt 2 / Real.pi ^ 2 < (3.87 : ℝ)) ∧
    (∀ (F : HartmannChannelFlow V),
      (3000 : ℝ) ≤ F.Ha →
      F.f_turb - f_lam F.Re F.Ha ≤ (3.87 : ℝ) * (max 0 (1 - Re_E F.Λ₁ F.Ha / F.Re)) ^ 2) ∧
    (∀ ε > 0, ∃ Ha₀ : ℝ, 0 ≤ Ha₀ ∧
      ∀ (F : HartmannChannelFlow V),
        Ha₀ ≤ F.Ha →
        F.f_turb - f_lam F.Re F.Ha ≤
          (27 * Real.sqrt 2 / Real.pi ^ 2 + ε) * (max 0 (1 - Re_E F.Λ₁ F.Ha / F.Re)) ^ 2) :=
  theorem3_item_ii_large_Ha

/-- **Theorem 3 Item (iii) (Conditional high-`Re` plateau `0.5732` and `4 √2 / π²` upper bound):**
Proves `0.5731 < 4 √2 / π² < 0.5732` unconditionally, uniform finite-`Re` bound, explicit `0.5732`
plateau for `Re ≥ 75000`, and `Re / Re_E → ∞` asymptotic upper bound with constant `4 √2 / π²`
on `HartmannChannelFlow V`. -/
theorem theorem_3_item_iii_high_Re_plateau {V : Type*} [AddCommGroup V] [Module ℝ V] :
    ((0.5731 : ℝ) < 4 * Real.sqrt 2 / Real.pi ^ 2 ∧ 4 * Real.sqrt 2 / Real.pi ^ 2 < 0.5732) ∧
    (∀ (F : HartmannChannelFlow V),
      F.f_turb ≤ f_lam F.Re F.Ha +
        (4 * Real.sqrt 2 / Real.pi ^ 2) * (1 + Real.pi ^ 2 / (4 * Real.sqrt 2 * F.Re)) ^ 3) ∧
    (∀ (F : HartmannChannelFlow V),
      (75000 : ℝ) ≤ F.Re → F.f_turb ≤ f_lam F.Re F.Ha + 0.5732) ∧
    (∀ ε > 0, ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ (F : HartmannChannelFlow V),
        R₀ ≤ F.Re / Re_E F.Λ₁ F.Ha →
        F.f_turb ≤ f_lam F.Re F.Ha + 4 * Real.sqrt 2 / Real.pi ^ 2 + ε) :=
  theorem3_item_iii_high_Re_plateau

/-! ## Theorem 4 (`thm:twod`) — Vertical Velocity and Departure from Two-Dimensional Flow -/

/-- **Theorem 4(a) (Conditional instantaneous modal vertical-velocity crushing bounds):**
Given `CrushingModalSnapshot ι`, proves the instantaneous modal slicewise (`1/2`) and
volume-averaged (`1/π`) crushing bounds (see `theorem_4_a_C1` for `C¹` modes discharging
`hVolLeSup`, `hFTC`, and `hPoincare` without those snapshot hypotheses). -/
theorem theorem_4_a {ι : Type*} (S : CrushingModalSnapshot ι) :
    let Ha := S.B0 * S.H * Real.sqrt (S.σ / S.μ)
    (∑' i, S.wSupSq i) ≤ (S.H ^ 2 / (S.μ * Ha * Real.cos S.θ)) * S.ε_inst ∧
    (∑' i, S.wVolSq i) ≤ (S.H ^ 2 / (Real.pi * S.μ * Ha * Real.cos S.θ)) * S.ε_inst :=
  theorem4_part_a_vertical_crushing S

/-- **Theorem 4(a) (Conditional `C¹` complex modal profiles):** Given `C¹` complex vertical
modes `w_hat : ι → ℝ → ℂ` vanishing at `±H` plus summability and `hDissFloor`, discharges
`hVolLeSup`, `hFTC`, and `hPoincare` completely via `ftc_trace_sup_sq_le_complex` and
`poincare_1d_dirichlet_complex` (3D Fourier–Thomson dissipation floor `hDissFloor` remains assumed). -/
theorem theorem_4_a_C1 {ι : Type*}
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
  theorem4_part_a_C1_modes hH hμ hσ hB0 hθ kx k hk w_hat dw_hat hw_deriv hdw_cont
    hw_negH hw_posH ε_inst hε hSumSup hSumVol hSumDiss hDissFloor

/-- **Theorem 4(a) Sharpness (1D vertical profiles):** Asymptotic `1/2` slicewise sharpness
realized by the explicit real profiles `g_α(u) = sinh(α u) / sinh(α H)` (`u = H - |z|`, for
every `ε ∈ (0, 1)`) and exact `1/π` volume-averaged sharpness realized by `w(z) = cos(π z / (2 H))`
with exact Mathlib Lebesgue integrals (matching `CrushingModalSnapshot Unit` data). -/
theorem theorem_4_a_sharpness {H μ σ B0 θ : ℝ}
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
  theorem4_part_a_sharpness hH hμ hσ hB0 hθ

/-- **Theorem 4(b) (Conditional instantaneous modal no-slip 3D-departure bounds):**
For cutoff `K ≥ 0` and `NoSlip2DizationSnapshot ιw ιt` (`θ = 0`, `m ≥ 1`), bounds the sum
`wSq + uPolSq + uTorSq + uMeanSq` of four nonnegative scalar modal allocations (no orthogonal
velocity decomposition is a field; poloidal term is not truncated at `K`). -/
theorem theorem_4_b {ιw ιt : Type*} (S : NoSlip2DizationSnapshot ιw ιt) :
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
        (1 + 4 * S.H ^ 2 * K ^ 2 / Real.pi ^ 2) * (S.H ^ 2 / (S.μ * Ha ^ 2)) * S.ε_tot) :=
  theorem4_part_b_noslip_2dization S

/-! ## Theorem 5 (`thm:obstacle`) — Drag and Torque on Immersed Bodies -/

/-- **Theorem 5(a) (Pure translation):** Finite-`Re` drag floor proved from an admissible
trajectory `v : ℝ → X` via instantaneous minimization and linear time averaging along `T_k > 0`,
plus conductivity monotonicity and concavity when `D_tot` is pointwise ordered and affine
(see `theorem_5_a_translation_primal_dual` for the direct Lemma 2.1 derivation without affineness). -/
theorem theorem_5_a_translation {X C : Type*} [Nonempty X]
    {U F_D D_avg : ℝ} (hU : 0 < U)
    (D_tot : X → C → ℝ) (hD_nonneg : ∀ x c, 0 ≤ D_tot x c)
    (c₀ : C) (v : ℝ → X) (T : ℕ → ℝ) (hT : ∀ k, 0 < T k)
    (hInt : ∀ k, IntegrableOn (fun t => D_tot (v t) c₀) (Ioc 0 (T k)) volume)
    (hAvg : Tendsto (fun k => (∫ t in Ioc 0 (T k), D_tot (v t) c₀) / T k) atTop (nhds D_avg))
    (hEnergy : D_avg ≤ F_D * U) :
    let F_Stokes := fun c => sInf (Set.range fun x => D_tot x c) / U
    F_Stokes c₀ ≤ F_D ∧
    (∀ c₁ c₂ : C, (∀ x, D_tot x c₁ ≤ D_tot x c₂) → F_Stokes c₁ ≤ F_Stokes c₂) ∧
    (∀ (c₁ c₂ c_mix : C) (lam : ℝ), lam ∈ Icc (0 : ℝ) 1 →
      (∀ x, D_tot x c_mix = (1 - lam) * D_tot x c₁ + lam * D_tot x c₂) →
      (1 - lam) * F_Stokes c₁ + lam * F_Stokes c₂ ≤ F_Stokes c_mix) :=
  theorem5_part_a_translation hU D_tot hD_nonneg c₀ v T hT hInt hAvg hEnergy

/-- **Theorem 5(a) (Direct Lemma 2.1 passive-form monotonicity and concavity at fixed `G`):**
Derives monotonicity and concavity of `F_Stokes(c) = U⁻¹ inf_u (D_visc u + (S c).J_tot (E_star u))`
in an abstract passive form `W_wall` at fixed `G` (without assuming `D_tot` is affine; that the
body conductivity `Σ_K` enters only through such a form is not formalized). -/
theorem theorem_5_a_translation_primal_dual {H L X C : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    [Nonempty X] {U : ℝ} (hU : 0 < U)
    (G : H →L[ℝ] L) (S : C → PrimalDualSystem H L) (hG : ∀ c, (S c).G = G)
    (D_visc : X → ℝ) (hDv : ∀ u, 0 ≤ D_visc u) (E_star : X → L) :
    let F_Stokes := fun c => sInf (Set.range fun u : X => D_visc u + (S c).J_tot (E_star u)) / U
    (∀ c₁ c₂ : C, (∀ η : H, (S c₁).W_wall η ≤ (S c₂).W_wall η) → F_Stokes c₁ ≤ F_Stokes c₂) ∧
    (∀ (c₁ c₂ c_mix : C) (lam : ℝ), lam ∈ Icc (0 : ℝ) 1 →
      (∀ η : H, (1 - lam) * (S c₁).W_wall η + lam * (S c₂).W_wall η ≤ (S c_mix).W_wall η) →
      (1 - lam) * F_Stokes c₁ + lam * F_Stokes c₂ ≤ F_Stokes c_mix) :=
  theorem5_part_a_translation_from_primalDual hU G S hG D_visc hDv E_star

/-- **Theorem 5(a) (conditional rotation):** Orbit-averaged torque floor for `ω > 0` along any
`T_k > 0` with convergent integrable averages (`T_k → ∞` not required), given `hEnergy`, `hInst`
(see `theorem_5_a_rotation_conductivity` for orbit-averaged conductivity monotonicity/concavity). -/
theorem theorem_5_a_rotation {ω τ_D D_avg τ_orbit : ℝ} (hω : 0 < ω)
    (T : ℕ → ℝ) (hT : ∀ k, 0 < T k)
    (D_inst τ_Stokes_t : ℝ → ℝ)
    (hD_int : ∀ k, IntegrableOn D_inst (Ioc 0 (T k)) volume)
    (hτ_int : ∀ k, IntegrableOn τ_Stokes_t (Ioc 0 (T k)) volume)
    (hD_avg : Tendsto (fun k => (∫ t in Ioc 0 (T k), D_inst t) / T k) atTop (nhds D_avg))
    (hτ_avg : Tendsto (fun k => (∫ t in Ioc 0 (T k), τ_Stokes_t t) / T k) atTop (nhds τ_orbit))
    (hEnergy : D_avg ≤ τ_D * ω)
    (hInst : ∀ t > 0, τ_Stokes_t t * ω ≤ D_inst t) :
    τ_orbit ≤ τ_D ∧
    (∀ τ₀ : ℝ, (∀ t > 0, τ_Stokes_t t = τ₀) → τ₀ ≤ τ_D) :=
  theorem5_part_a_rotation hω T hT D_inst τ_Stokes_t hD_int hτ_int hD_avg hτ_avg hEnergy hInst

/-- **Theorem 5(a) (Rotational orbit-average conductivity monotonicity and concavity):**
If the fixed-orientation Stokes torque `τ_Stokes_t t c` is monotone nondecreasing and concave
in conductivity data `c` for every `t > 0`, its orbit average `τ_orbit c` along any `T_k > 0`
inherits monotonicity and concavity in `c`. -/
theorem theorem_5_a_rotation_conductivity {C : Type*}
    (T : ℕ → ℝ) (hT : ∀ k, 0 < T k)
    (τ_Stokes_t : ℝ → C → ℝ) (τ_orbit : C → ℝ)
    (hτ_int : ∀ c k, IntegrableOn (fun t => τ_Stokes_t t c) (Ioc 0 (T k)) volume)
    (hτ_avg : ∀ c, Tendsto (fun k => (∫ t in Ioc 0 (T k), τ_Stokes_t t c) / T k) atTop (nhds (τ_orbit c))) :
    (∀ c₁ c₂ : C, (∀ t > 0, τ_Stokes_t t c₁ ≤ τ_Stokes_t t c₂) → τ_orbit c₁ ≤ τ_orbit c₂) ∧
    (∀ (c₁ c₂ c_mix : C) (lam : ℝ), lam ∈ Icc (0 : ℝ) 1 →
      (∀ t > 0, (1 - lam) * τ_Stokes_t t c₁ + lam * τ_Stokes_t t c₂ ≤ τ_Stokes_t t c_mix) →
      (1 - lam) * τ_orbit c₁ + lam * τ_orbit c₂ ≤ τ_orbit c_mix) :=
  theorem5_part_a_rotation_conductivity T hT τ_Stokes_t τ_orbit hτ_int hτ_avg

/-- **Theorem 5(b)(i) (conditional):** Scalar AM–GM and `ε ↓ 0` Ludford drag reduction given
`hEnergy` and averaged maximal-area `hStampacchia` (3D obstacles/slices not defined in Lean). -/
theorem theorem_5_b_i {μ σ B0 U F_D D_avg A_max : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (hB0 : 0 ≤ B0) (hU : 0 < U)
    (hEnergy : D_avg ≤ F_D * U)
    (hStampacchia : ∀ ε ∈ Ioo (0 : ℝ) U,
      ∃ G_ε J_ε Q_ε : ℝ,
        0 ≤ G_ε ∧ 0 ≤ J_ε ∧ 0 ≤ Q_ε ∧
        μ * G_ε + J_ε ≤ D_avg ∧
        (B0 * Q_ε) ^ 2 ≤ J_ε * (G_ε / σ) ∧
        (U - ε) ^ 2 * A_max ≤ Q_ε)
    (hAmax : 0 ≤ A_max) :
    2 * Real.sqrt (μ * σ) * B0 * U * A_max ≤ F_D :=
  theorem5_part_b_i_ludford_drag_floor hμ hσ hB0 hU hEnergy hStampacchia hAmax

/-- **Theorem 5(b)(ii) (Flat-disk drag floor from supplied half-space floors):** For
`μ, σ, U > 0` and `B₀ ≥ 0`, sums supplied upper and lower half-space dissipation floors
`hUpper`, `hLower`, combines with `hEnergy`, and divides by `U`. -/
theorem theorem_5_b_ii {μ σ B0 U F_D D_plus D_minus areaD : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (hB0 : 0 ≤ B0) (hU : 0 < U)
    (hEnergy : D_plus + D_minus ≤ F_D * U)
    (hUpper : Real.sqrt (μ * σ) * B0 * U ^ 2 * areaD ≤ D_plus)
    (hLower : Real.sqrt (μ * σ) * B0 * U ^ 2 * areaD ≤ D_minus) :
    2 * Real.sqrt (μ * σ) * B0 * U * areaD ≤ F_D :=
  theorem5_part_b_ii_flat_disk_drag_floor hμ hσ hB0 hU hEnergy hUpper hLower

/-- **Theorem 5(c) (Abstract infimum domain monotonicity):** For nonempty `X₂`, `U > 0`, and
nonnegative `D₁`, proves `sInf (Set.range D₁) / U ≤ sInf (Set.range D₂) / U` given a
dissipation-nonincreasing map `embed` and `hLe` (geometric/conductivity criteria (i)–(ii) for
`K₁ ⊆ K₂` are not formalized). -/
theorem theorem_5_c {X₁ X₂ : Type*} [Nonempty X₂]
    {U : ℝ} (hU : 0 < U) (D₁ : X₁ → ℝ) (D₂ : X₂ → ℝ) (hD₁_nn : ∀ x, 0 ≤ D₁ x)
    (embed : X₂ → X₁) (hLe : ∀ x : X₂, D₁ (embed x) ≤ D₂ x) :
    sInf (Set.range D₁) / U ≤ sInf (Set.range D₂) / U :=
  theorem5_part_c_domain_monotonicity hU D₁ D₂ hD₁_nn embed hLe

/-- **Theorem 5(d)(i)–(ii):** Algebraic 2D streamfunction cancellation in `ℝ³` and curl components
of the linear rotational EMF from basis-vector values (no cylinder BVP or Galilean transform). -/
theorem theorem_5_d_i (σ B0 dΨ_dx dΨ_dy : ℝ) (Ω B0_vec : Vec3) :
    (cross3 (streamVel2D dΨ_dx dΨ_dy) (B0 • ezVec) = (-B0) • grad2D dΨ_dx dΨ_dy ∧
     σ • (-((-B0) • grad2D dΨ_dx dΨ_dy) + cross3 (streamVel2D dΨ_dx dΨ_dy) (B0 • ezVec)) = 0) ∧
    WithLp.toLp 2
      ![(sphereRotEMF Ω B0_vec eyVec) 2 - (sphereRotEMF Ω B0_vec ezVec) 1,
        (sphereRotEMF Ω B0_vec ezVec) 0 - (sphereRotEMF Ω B0_vec exVec) 2,
        (sphereRotEMF Ω B0_vec exVec) 1 - (sphereRotEMF Ω B0_vec eyVec) 0] =
      cross3 Ω B0_vec :=
  ⟨theorem5_part_d_i_zero_joule_2d_streamfunction σ B0 dΨ_dx dΨ_dy,
   theorem5_part_d_i_rotational_emf_curl Ω B0_vec⟩

/-- **Theorem 5(d)(ii) (Conditional conducting-sphere rotational torque floor):** For
`σ_K, R, ω > 0`, proves `τ_D ≥ (2π/15) σ_K ω B₀² R⁵ sin²α = (1/10) σ_K ω B₀² V_K R² sin²α` via
literal 3D Lebesgue integration over `Metric.ball (0 : Vec3) R` given `hCross` and `hThomson`
(vacuum attainment and exact creeping torque are not formalized). -/
theorem theorem_5_d_ii {σ_K R ω B0 α τ_D : ℝ} (Ω B0_vec : Vec3)
    (hσK : 0 < σ_K) (hR : 0 < R) (hω : 0 < ω)
    (hCross : ‖cross3 Ω B0_vec‖ ^ 2 = ω ^ 2 * B0 ^ 2 * (Real.sin α) ^ 2)
    (hThomson :
      2 * (∫ r in Metric.ball (0 : Vec3) R, ⟪sphereEddyCurrent σ_K Ω B0_vec r, sphereRotEMF Ω B0_vec r⟫) -
        (1 / σ_K) * (∫ r in Metric.ball (0 : Vec3) R, ‖sphereEddyCurrent σ_K Ω B0_vec r‖ ^ 2) ≤
        τ_D * ω) :
    sphereTorqueFloor σ_K ω B0 R α ≤ τ_D ∧
    sphereTorqueFloor σ_K ω B0 R α =
      (1 / 10 : ℝ) * σ_K * ω * B0 ^ 2 * sphereVol R * R ^ 2 * (Real.sin α) ^ 2 :=
  theorem5_part_d_ii_conducting_sphere_torque Ω B0_vec hσK hR hω hCross hThomson

/-- **Theorem 5(d)(ii) (Conditional `σ_K → ∞` linear torque lower bound and divergence):**
Given the uniform linear power floor `hFloor` for all `σ_K > 0` at fixed `R, ω > 0` and
`Ω × B₀ ≠ 0`, proves linear lower growth of `τ_D` and divergence of `τ_D ω` and `τ_D` to `+∞`
(see `theorem_5_d_ii_divergence_thomson` for the direct 3D-ball Thomson-integral version). -/
theorem theorem_5_d_ii_divergence {R ω : ℝ} {Ω B0_vec : Vec3}
    (hR : 0 < R) (hω : 0 < ω) (hCross : cross3 Ω B0_vec ≠ 0)
    (τ_D : ℝ → ℝ)
    (hFloor : ∀ σ_K > 0, (2 * Real.pi / 15) * σ_K * R ^ 5 * ‖cross3 Ω B0_vec‖ ^ 2 ≤ τ_D σ_K * ω) :
    (∀ σ_K > 0, ((2 * Real.pi / 15) * R ^ 5 * ‖cross3 Ω B0_vec‖ ^ 2 / ω) * σ_K ≤ τ_D σ_K) ∧
    Tendsto (fun σ_K => τ_D σ_K * ω) atTop atTop ∧ Tendsto τ_D atTop atTop :=
  theorem5_part_d_ii_divergence hR hω hCross τ_D hFloor

/-- **Theorem 5(d)(ii) (Conditional `σ_K → ∞` divergence directly from 3D ball Thomson integral):**
Eliminates `hFloor` by computing the exact 3D Lebesgue integral over `Metric.ball (0 : Vec3) R`
directly from `hThomson` for all `σ_K > 0` (PDE Thomson dual inequality `hThomson` remains assumed). -/
theorem theorem_5_d_ii_divergence_thomson {R ω : ℝ} {Ω B0_vec : Vec3}
    (hR : 0 < R) (hω : 0 < ω) (hCross : cross3 Ω B0_vec ≠ 0)
    (τ_D : ℝ → ℝ)
    (hThomson : ∀ σ_K > 0,
      2 * (∫ r in Metric.ball (0 : Vec3) R, ⟪sphereEddyCurrent σ_K Ω B0_vec r, sphereRotEMF Ω B0_vec r⟫) -
        (1 / σ_K) * (∫ r in Metric.ball (0 : Vec3) R, ‖sphereEddyCurrent σ_K Ω B0_vec r‖ ^ 2) ≤
        τ_D σ_K * ω) :
    (∀ σ_K > 0, ((2 * Real.pi / 15) * R ^ 5 * ‖cross3 Ω B0_vec‖ ^ 2 / ω) * σ_K ≤ τ_D σ_K) ∧
    Tendsto (fun σ_K => τ_D σ_K * ω) atTop atTop ∧ Tendsto τ_D atTop atTop :=
  theorem5_part_d_ii_divergence_of_thomson hR hω hCross τ_D hThomson

end LiquidMetalMHD.Paper
