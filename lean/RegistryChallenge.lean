-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-!
# RegistryChallenge — Standalone Challenge Statements for the paper (Version 1, v2 release)

Canonical definitions for the Lean 4 (`v4.37.1`) formalization of version 1 of
*Magnetic Fields Enforce a Drag Floor for Every Shape Moving Along Them Through Liquid Metal*.

All definitions used by the compared statements (Lemma 2.1 and Theorems 1–5) live in this
single module. The six structures below bundle physical/geometric parameters, governing
3D inductionless MHD energy balances and weak-form identities, classical functional-analytic
inequalities not yet in Mathlib `v4.37.1`, and paper-derived intermediate modal, variational,
or boundary-layer estimates (documented explicitly in `README.md`, `WHAT_TO_READ.md`, and
`CLAIM_MAP.tsv`).
-/

@[expose] public section

noncomputable section

namespace LiquidMetalMHD

open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace BigOperators

/-! ## 0. Euclidean 3D Vector Helpers and Shared Hilbert Primal–Dual System (Lemma 2.1) -/

/-- Three-dimensional Euclidean vector space `ℝ³`. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Standard unit basis vector `e_x = (1, 0, 0)`. -/
def exVec : Vec3 := WithLp.toLp 2 ![1, 0, 0]

/-- Standard unit basis vector `e_y = (0, 1, 0)`. -/
def eyVec : Vec3 := WithLp.toLp 2 ![0, 1, 0]

/-- Standard unit basis vector `e_z = (0, 0, 1)`. -/
def ezVec : Vec3 := WithLp.toLp 2 ![0, 0, 1]

/-- Cross product on `Vec3 = EuclideanSpace ℝ (Fin 3)`. -/
def cross3 (u v : Vec3) : Vec3 :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v))

/--
Abstract Hilbert-space formulation of the joint fluid–solid Ohm–Poisson variational system
of Section 2 (`Lemma 2.1` / `lem:primal_dual`).

Here `H` represents the complete quotient potential Hilbert space `H_ℰ`, `L` represents the
unweighted whitened current Hilbert space `L²(D_cond)`, `G : H →L[ℝ] L` is the whitened
gradient operator `Σ^{1/2} ∇` (so `E_star = Σ^{1/2} (u × B₀ - ∇ψ_*)`, with `ψ_* = 0` in bounded
and periodic cases, and `J_min = Σ^{-1/2} J_phys`, i.e., physical current `J_phys = Σ^{1/2} J_min`;
equivalently, in the weighted space `L²(D_cond; Σ⁻¹)` one takes `G = Σ ∇`), and `B_wall` is a bounded,
symmetric, nonnegative passive wall bilinear form `ℬ_wall`, with joint coercivity `hcoerc`
supplied as a structure field.
-/
structure PrimalDualSystem (H L : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L] where
  /-- Weighted gradient map `η ↦ Σ^{1/2} ∇η`. -/
  G : H →L[ℝ] L
  /-- Symmetric nonnegative passive wall bilinear form `ℬ_wall(η₁, η₂)`. -/
  B_wall : H →L[ℝ] H →L[ℝ] ℝ
  /-- Symmetry of `ℬ_wall`. -/
  hB_symm : ∀ x y : H, B_wall x y = B_wall y x
  /-- Nonnegativity (passivity) of `ℬ_wall`. -/
  hB_nonneg : ∀ x : H, 0 ≤ B_wall x x
  /-- Coercivity constant of the joint electrical seminorm `q_ℰ`. -/
  c_coerc : ℝ
  /-- Strict positivity of the coercivity constant. -/
  hc_pos : 0 < c_coerc
  /-- Coercivity `c_coerc ‖η‖² ≤ ‖G η‖² + ℬ_wall(η, η)` on `H_ℰ`. -/
  hcoerc : ∀ x : H, c_coerc * ‖x‖ ^ 2 ≤ ‖G x‖ ^ 2 + B_wall x x

namespace PrimalDualSystem

variable {H L : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]

/-- Passive wall quadratic dissipation functional `𝒲_wall(η) = ℬ_wall(η, η)`. -/
def W_wall (S : PrimalDualSystem H L) (η : H) : ℝ := S.B_wall η η

/-- Joint electrical seminorm `q_ℰ(η) = ‖G η‖² + 𝒲_wall(η)`. -/
def qE (S : PrimalDualSystem H L) (η : H) : ℝ := ‖S.G η‖ ^ 2 + S.W_wall η

/-- Primal Dirichlet–Ohm objective `‖E_* - G η‖² + 𝒲_wall(η)` (eq. `eq:lem_primal`). -/
def primalObj (S : PrimalDualSystem H L) (E_star : L) (η : H) : ℝ :=
  ‖E_star - S.G η‖ ^ 2 + S.W_wall η

/-- Exact joint Joule dissipation `𝒥_tot[u] = inf_{η ∈ H_ℰ} (‖E_* - G η‖² + 𝒲_wall(η))`. -/
def J_tot (S : PrimalDualSystem H L) (E_star : L) : ℝ :=
  sInf (Set.range (S.primalObj E_star))

/-- Wall-and-cut Legendre conjugate `𝒲_wall*(J_t) = sup_{η ∈ H_ℰ} (2⟪J_t, G η⟫ - 𝒲_wall(η))`
(eq. `eq:lem_wstar`). -/
def W_wall_conj (S : PrimalDualSystem H L) (J_t : L) : ℝ :=
  sSup (Set.range fun η : H => 2 * ⟪J_t, S.G η⟫ - S.W_wall η)

/-- Hilbert admissibility of a test current `J_t`: finite wall Legendre conjugate
(`𝒲_wall*(J_t) < ∞`). -/
def IsAdmissibleCurrent (S : PrimalDualSystem H L) (J_t : L) : Prop :=
  BddAbove (Set.range fun η : H => 2 * ⟪J_t, S.G η⟫ - S.W_wall η)

/-- Thomson dual objective `2⟪J_t, E_*⟫ - ‖J_t‖² - 𝒲_wall*(J_t)` (eq. `eq:lem_dual`). -/
def dualObj (S : PrimalDualSystem H L) (E_star J_t : L) : ℝ :=
  2 * ⟪J_t, E_star⟫ - ‖J_t‖ ^ 2 - S.W_wall_conj J_t

/-- Wall-free divergence-free test current (`J_t · n = 0` on `Γ_ext`, zero periodic cut):
`⟪J_t, G η⟫ = 0` for all `η ∈ H_ℰ`. -/
def IsWallFreeCurrent (S : PrimalDualSystem H L) (J_t : L) : Prop :=
  ∀ η : H, ⟪J_t, S.G η⟫ = 0

end PrimalDualSystem

/-! ## 1. Theorem 1 (`thm:rbmc`) — 3D Rayleigh–Bénard Magnetoconvection -/

/-- Effective Chandrasekhar number `Q_eff(θ) = Q cos² θ` for oblique field tilt `θ`. -/
def Q_eff (Q θ : ℝ) : ℝ := Q * (Real.cos θ) ^ 2

/-- Modewise stress-free critical Rayleigh curve `((π² + k²) ((π² + k²)² + π² Q_eff)) / k²`. -/
def Ra_c_FS_mode (Qeff k : ℝ) : ℝ :=
  (Real.pi ^ 2 + k ^ 2) * ((Real.pi ^ 2 + k ^ 2) ^ 2 + Real.pi ^ 2 * Qeff) / k ^ 2

/-- Stress-free continuous-wavenumber onset threshold `Ra_c^FS(Q_eff)` (eq. `eq:t1_lockout`). -/
def Ra_c_FS (Qeff : ℝ) : ℝ :=
  sInf ((fun k : ℝ => Ra_c_FS_mode Qeff k) '' Set.Ioi 0)

/-- Unimodular phase-transformed vertical velocity Fourier mode
`w̃_{k_h}(z) = exp(i k_x (tan θ) z) ŵ_{k_h}(z)` (eq. `eq:t1_unimodular`). -/
def unimodularGauge (kx θ : ℝ) (w_hat : ℝ → ℂ) (z : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((kx * Real.tan θ * z : ℝ) : ℂ)) * w_hat z

/-- Piecewise-smooth `H²₀(0,1)` boundary-layer test profile `φ_δ(z) = sin²(π z / δ) 1_{[0,δ]}(z)`
used in Step 1.4 (`thm:rbmc`(a)(iv)). -/
def phiDelta (δ z : ℝ) : ℝ :=
  if z ∈ Set.Icc 0 δ then (Real.sin (Real.pi * z / δ)) ^ 2 else 0

/-- Characteristic root squared `α₊² = ½(2k² + Q + √(Q² + 4k²Q))` of the vertical-field
poloidal operator `(∂_z² - α₊²)(∂_z² - α₋²)` in Step 1.6. -/
def alphaPlusSq (k Q : ℝ) : ℝ :=
  (2 * k ^ 2 + Q + Real.sqrt (Q ^ 2 + 4 * k ^ 2 * Q)) / 2

/-- Characteristic root squared `α₋² = ½(2k² + Q - √(Q² + 4k²Q))` in Step 1.6. -/
def alphaMinusSq (k Q : ℝ) : ℝ :=
  (2 * k ^ 2 + Q - Real.sqrt (Q ^ 2 + 4 * k ^ 2 * Q)) / 2

/-- Auxiliary boundary-layer hyperbolic function `h_B(z)` solving
`(-∂_z² + α₊²) h_B = sinh(α₋(1-z))/sinh(α₋)` in Step 1.6 item 2. -/
def hB (αp αm z : ℝ) : ℝ :=
  (Real.sinh (αm * (1 - z)) / Real.sinh αm - Real.sinh (αp * (1 - z)) / Real.sinh αp) /
    (αp ^ 2 - αm ^ 2)

/-- Boundary slope matrix entry `M₀₀ = (α₊ coth α₊ - α₋ coth α₋) / (α₊² - α₋²)` (Step 1.6). -/
def greenM00 (αp αm : ℝ) : ℝ :=
  (αp * Real.coth αp - αm * Real.coth αm) / (αp ^ 2 - αm ^ 2)

/-- Boundary slope matrix entry `M₀₁ = (α₋ / sinh α₋ - α₊ / sinh α₊) / (α₊² - α₋²)` (Step 1.6). -/
def greenM01 (αp αm : ℝ) : ℝ :=
  (αm / Real.sinh αm - αp / Real.sinh αp) / (αp ^ 2 - αm ^ 2)

/-- Exact 1D Dirichlet Green's function of `-∂_z² + α²` on `[0, 1]`. -/
def greenDirichlet (α z z' : ℝ) : ℝ :=
  Real.sinh (α * min z z') * Real.sinh (α * (1 - max z z')) / (α * Real.sinh α)

/-- Exact 1D stress-free Green's function `G_FS(z, z')` of `(∂_z² - α_+²)(∂_z² - α_-²)` on `[0, 1]`. -/
def greenFS (αp αm z z' : ℝ) : ℝ :=
  (greenDirichlet αm z z' - greenDirichlet αp z z') / (αp ^ 2 - αm ^ 2)

/-- Boundary correction coefficient `A(z')` of `G_NS - G_FS` at `z = 1` (Step 1.6 item 2). -/
def greenA (αp αm z' : ℝ) : ℝ :=
  -(greenM00 αp αm * hB αp αm (1 - z') - greenM01 αp αm * hB αp αm z') /
    (greenM00 αp αm ^ 2 - greenM01 αp αm ^ 2)

/-- Boundary correction coefficient `B(z')` of `G_NS - G_FS` at `z = 0` (Step 1.6 item 2). -/
def greenB (αp αm z' : ℝ) : ℝ :=
  -(greenM00 αp αm * hB αp αm z' - greenM01 αp αm * hB αp αm (1 - z')) /
    (greenM00 αp αm ^ 2 - greenM01 αp αm ^ 2)

/-- Exact 1D clamped (no-slip) Green's function `G_NS(z, z')` of `(∂_z² - α_+²)(∂_z² - α_-²)` on `[0, 1]`. -/
def greenNS (αp αm z z' : ℝ) : ℝ :=
  greenFS αp αm z z' + greenA αp αm z' * hB αp αm (1 - z) + greenB αp αm z' * hB αp αm z

/-- Explicit domain-dependent finite-Prandtl threshold constant
`C_fin(Ω) = 2 C_3(Ω) C_S(Ω) |Ω|^{1/2} / (3^{1/4} √e)` (Theorem 1(c)). -/
def C_fin (C3 CS vol : ℝ) : ℝ :=
  2 * C3 * CS * Real.sqrt vol / ((3 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.exp 1))

/-- Modal spectral data for the conditional Theorem 1(a)(iii) conduction-lockout reduction.
Bundles parameters (`Ra > 0`, `Q ≥ 0`, `0 ≤ θ ≤ π/2`, `Nu ≥ 1`, positive wavenumbers,
nonnegative modal and mean energies, summability) together with the paper's Step 1.3
modal kinetic–Joule, thermal, flux, and mean-temperature boundary-layer estimates
(`hKE`, `hTh`, `hFlux`, `hMeanBL`). -/
structure RBMCModalBalance (ι : Type*) where
  Ra : ℝ
  Q : ℝ
  θ : ℝ
  Nu : ℝ
  hRa : 0 < Ra
  hQ : 0 ≤ Q
  hθ : θ ∈ Set.Icc 0 (Real.pi / 2)
  /-- Horizontal wavenumber magnitude `k_i > 0` for each nonzero mode `i : ι`. -/
  k : ι → ℝ
  hk : ∀ i, 0 < k i
  /-- Long-time averaged modal `L²` energy of vertical velocity `⟨‖ŵ_i‖₂²⟩_t ≥ 0`. -/
  W2 : ι → ℝ
  hW2 : ∀ i, 0 ≤ W2 i
  /-- Long-time averaged modal `L²` energy of temperature fluctuation `⟨‖ϑ̂_i‖₂²⟩_t ≥ 0`. -/
  T2 : ι → ℝ
  hT2 : ∀ i, 0 ≤ T2 i
  /-- Long-time averaged horizontal-mean vertical gradient energy `⟨|∂_z ϑ̄|²⟩ ≥ 0`. -/
  meanGradSq : ℝ
  hmeanGradSq : 0 ≤ meanGradSq
  /-- Summability of modal buoyancy/dissipation series. -/
  hSumW : Summable (fun i => ((Real.pi ^ 2 + k i ^ 2) ^ 2 + Real.pi ^ 2 * Q_eff Q θ) / k i ^ 2 * W2 i)
  hSumT : Summable (fun i => (Real.pi ^ 2 + k i ^ 2) * T2 i)
  hSumWT : Summable (fun i => Real.sqrt (W2 i) * Real.sqrt (T2 i))
  /-- Kinetic–Joule energy inequality combined with unimodular floor (eq. `eq:t1_unimodular`)
  and 1D Poincaré (`EXT-1`). -/
  hKE : (∑' i, ((Real.pi ^ 2 + k i ^ 2) ^ 2 + Real.pi ^ 2 * Q_eff Q θ) / k i ^ 2 * W2 i) ≤
      Ra * (Nu - 1)
  /-- Thermal variance balance `⟨|∇ϑ|²⟩ = Nu - 1` decomposed into horizontal mean + nonzero modes. -/
  hTh : meanGradSq + (∑' i, (Real.pi ^ 2 + k i ^ 2) * T2 i) ≤ Nu - 1
  /-- Buoyancy flux identity `Nu - 1 = ⟨w ϑ⟩` bounded by modal Cauchy–Schwarz. -/
  hFlux : Nu - 1 ≤ ∑' i, Real.sqrt (W2 i) * Real.sqrt (T2 i)
  /-- Mean-temperature integral identity over `[0, δ]` (Step 1.3): for every `δ ∈ (0, 1/2]`,
  `δ (Nu - 1) ≤ √δ √meanGradSq + (4 δ² / π²) √Ra (Nu - 1)`. -/
  hMeanBL : ∀ δ ∈ Set.Ioc 0 (1 / 2 : ℝ),
      δ * (Nu - 1) ≤ Real.sqrt δ * Real.sqrt meanGradSq +
        (4 * δ ^ 2 / Real.pi ^ 2) * Real.sqrt Ra * max 0 (Nu - 1)
  /-- Nusselt number satisfies `Nu ≥ 1` (since `⟨|∇ϑ|²⟩ = Nu - 1 ≥ 0`). -/
  hNu_ge_one : 1 ≤ Nu

/-- Bounded-operator data for the separate oblique modal estimate of Step 1.7
(`theorem_1_b_ii_modal`) on a real Hilbert space `H`. Stores positive self-adjoint bounded
operators `A_op, Ared_op` with bounded right inverses `A_inv, Ared_inv`, form domination
`hFormDom`, positive parameters (`k, Qeff, Ra > 0`, `0 < δ ≤ 1/2`), arbitrary vectors
`θ_b, ψ_δ : H`, `E_k ≥ 0`, and the Step 1.7 reduced-operator inverse estimates `hBL`, `hGlob`.
Bounded-operator inversion monotonicity (`loewner_inv_antitone_of_form`) is proved in Lean. -/
structure ObliquePoloidalMode (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] where
  k : ℝ
  Qeff : ℝ
  Ra : ℝ
  δ : ℝ
  hk : 0 < k
  hQeff : 0 < Qeff
  hRa : 0 < Ra
  hδ : δ ∈ Set.Ioc 0 (1 / 2 : ℝ)
  /-- Full poloidal quadratic form `A_tilde` (symmetric positive) and reduced form `A_red`. -/
  A_op : H →L[ℝ] H
  Ared_op : H →L[ℝ] H
  A_inv : H →L[ℝ] H
  Ared_inv : H →L[ℝ] H
  hA_sa : IsSelfAdjoint A_op
  hAred_sa : IsSelfAdjoint Ared_op
  hA_inv_sa : IsSelfAdjoint A_inv
  hAred_inv_sa : IsSelfAdjoint Ared_inv
  hA_pos : ∀ x, 0 ≤ ⟪x, A_op x⟫
  hAred_pos : ∀ x, 0 ≤ ⟪x, Ared_op x⟫
  hA_right_inv : ∀ x, A_op (A_inv x) = x
  hAred_right_inv : ∀ x, Ared_op (Ared_inv x) = x
  /-- Form domination `A_red ⪯ A_tilde` (from `((∂_z - iγ)² - k²)² ≥ k⁴ I`). -/
  hFormDom : ∀ x, ⟪x, Ared_op x⟫ ≤ ⟪x, A_op x⟫
  /-- Temperature fluctuation mode `θ_b` and its boundary-layer restriction `ψ_δ = 1_{I_δ} θ_b`. -/
  θ_b : H
  ψ_δ : H
  /-- Modal Dirichlet energy `E_k = ‖∂_z θ_b‖² + k² ‖θ_b‖² ≥ 0`. -/
  E_k : ℝ
  hEk : 0 ≤ E_k
  /-- Boundary-layer 1D Poincaré (`EXT-1`) on `I_δ = [0, δ] ∪ [1-δ, 1]`. -/
  hBL : ⟪ψ_δ, Ared_inv ψ_δ⟫ ≤ (4 * δ ^ 2 / (Real.pi ^ 2 * Real.sqrt Qeff)) ^ 2 * E_k
  /-- Global spectral lower bound `A_red ⪰ (π² Q_eff + k⁴) I` (`EXT-1`). -/
  hGlob : ⟪θ_b, Ared_inv θ_b⟫ ≤ E_k / ((Real.pi ^ 2 * Qeff + k ^ 4) * k ^ 2)

/-! ## 2. Theorem 2 (`thm:duct`) — 3D Duct Resistance, Fringing Fields, and Hunt Jets -/

/-- Insulating-wall finite-`Ha` 3D fringing-field pressure-drop lower bound (eq. `eq:t2_fringe_ins`). -/
def fringeInsulatingFloor (σ B0 U a b Ha L_f L_0 L_eff δ : ℝ) : ℝ :=
  σ * B0 ^ 2 * U * a /
    (L_f / δ + 2 * Real.sqrt (a / δ) * Real.coth (L_0 / Real.sqrt (a * δ)) +
      Ha ^ 2 * δ ^ 3 / (20 * b ^ 2 * L_eff))

/-- Thin conducting-sidewall finite-`Ha` 3D fringing-field lower bound (eq. `eq:t2_fringe_cond`). -/
def fringeConductingFloor (σ B0 U a c_S L_f L_0 : ℝ) : ℝ :=
  Real.sqrt c_S / (2 * Real.coth (L_0 / (a * Real.sqrt c_S)) + L_f / (a * Real.sqrt c_S)) *
    (σ * B0 ^ 2 * U * a)

/-- Explicit Hunt-jet primal ceiling constant `C₁ = (13/35)(504/13)^{1/4}` (eq. `eq:t2_hunt_primal`). -/
def huntC1 : ℝ := (13 / 35 : ℝ) * (504 / 13 : ℝ) ^ ((1 : ℝ) / 4)

/-- Explicit Hunt-jet primal ceiling constant `C₂ = (9/10)(13/504)^{1/4}` (eq. `eq:t2_hunt_primal`). -/
def huntC2 : ℝ := (9 / 10 : ℝ) * (13 / 504 : ℝ) ^ ((1 : ℝ) / 4)

/-- Explicit Hunt-jet sidewall flux deficit parameter `η(Δ)` (Theorem 2(d)(ii)). -/
def huntEta (a b Ha Δ : ℝ) : ℝ :=
  Real.sqrt ((4 * (a / b) + 4 * b / (3 * Δ)) *
    (huntC1 * Ha ^ (-(1 : ℝ) / 2) + huntC2 * Ha ^ (-(3 : ℝ) / 2)))

/-- Cubic-parabolic Hunt sidewall trial shape function `g(ξ) = 6 ξ (1 - ξ)` (Step 2.5). -/
def huntG (ξ : ℝ) : ℝ := 6 * ξ * (1 - ξ)

/-- Primitive `G(ξ) = ∫₀^ξ g(t) dt = 3 ξ² - 2 ξ³` (Step 2.5). -/
def huntGPrim (ξ : ℝ) : ℝ := 3 * ξ ^ 2 - 2 * ξ ^ 3

/-- Exponential fringing cutoff `f(s) = sinh((L₀ - s) / ℓ) / sinh(L₀ / ℓ)` (Steps 2.3–2.4). -/
def fringeCutoff (L_0 ℓ s : ℝ) : ℝ :=
  Real.sinh ((L_0 - s) / ℓ) / Real.sinh (L_0 / ℓ)

/-- Conducting-sidewall converse lower bound coefficient `c_S / (c_S + b²/(3a²))` (Theorem 2(d)(iii)). -/
def huntConverseCoeff (a b c_S : ℝ) : ℝ :=
  c_S / (c_S + b ^ 2 / (3 * a ^ 2))

/-! ## 3. Theorem 3 (`thm:friction`) — Turbulent Hartmann Channel Friction Enclosure -/

/-- Exact laminar Hartmann friction factor coefficient `M(Ha)` (eq. `eq:t3_flam`). -/
def hartmannM (Ha : ℝ) : ℝ :=
  if Ha = 0 then 3 else Ha ^ 2 * Real.tanh Ha / (Ha - Real.tanh Ha)

/-- Exact laminar Hartmann Fanning friction factor `f_lam(Re, Ha) = 2 M(Ha) / Re` (eq. `eq:t3_flam`). -/
def f_lam (Re Ha : ℝ) : ℝ := 2 * hartmannM Ha / Re

/-- Analytical monotone energy-stability threshold `Re_E(Ha)` parameterized by the
2D radial disk first Dirichlet eigenvalue `Λ₁ = j₀₁² / 4` (eq. `eq:t3_reE`). -/
def Re_E (Λ₁ Ha : ℝ) : ℝ :=
  max (Real.pi ^ 2 / (2 * Real.sqrt 2 * hartmannM Ha))
      (Real.sqrt 2 * Λ₁ * (Ha - Real.tanh Ha))

/-- Dimensionless background boundary-layer parameter `K` (Theorem 3). -/
def hartmannK (Λ₁ Re Ha : ℝ) : ℝ :=
  (2 * Real.sqrt 2 / Real.pi ^ 2) * max Re (3 * Re_E Λ₁ Ha)

/-- Piecewise-cubic turbulent excess modulation function `ψ(ϱ)` (eq. `eq:t3_psi`). -/
def frictionPsi (ϱ : ℝ) : ℝ :=
  if ϱ ≤ 1 / 3 then 1
  else if ϱ < 1 then (27 / 4 : ℝ) * ϱ * (1 - ϱ) ^ 2
  else 0

/-- Laminar Hartmann velocity profile `U_H(z)` on `[-H, H]` (Step 3.2). -/
def hartmannProfile (U_m H Ha z : ℝ) : ℝ :=
  if Ha = 0 then (3 / 2 : ℝ) * U_m * (1 - (z / H) ^ 2)
  else U_m * (Ha / (Ha - Real.tanh Ha)) * (1 - Real.cosh (Ha * z / H) / Real.cosh Ha)

/-- Piecewise-linear boundary-layer background profile `U_δ(z)` on `[-H, H]` (Step 3.2). -/
def blProfile (U_m H δ z : ℝ) : ℝ :=
  (U_m / (1 - δ / (2 * H))) * min 1 ((H - |z|) / δ)

/-- Viscous friction factor of the piecewise-linear profile `U_δ` at `d = δ/H = (K + 1/2)⁻¹` (Step 3.4). -/
def f_visc_bl (Re d : ℝ) : ℝ :=
  (2 / Re) * (1 / (d * (1 - d / 2) ^ 2))

/-- Joule friction factor of the piecewise-linear profile `U_δ` at `d = δ/H` (Step 3.4). -/
def f_joule_bl (Re Ha d : ℝ) : ℝ :=
  (2 * Ha ^ 2 / Re) * ((d / 3) * (1 - 3 * d / 4) / (1 - d / 2) ^ 2)

/-- Abstract Hartmann channel flow data for the conditional Theorem 3 reduction on a real
vector space `V` with symmetric positive semidefinite bilinear form `Qb`.
Supplies positive `Re, U_m, H, ν`, nonnegative `Ha`, normalization identities, the Leray–Hopf
energy inequality (`Qb u u ≤ P`), laminar and boundary-layer profile dissipations
(`hLamDiss`, `hBlDiss`), Euler–Lagrange orthogonalities (`hLamOrth_u`, `hLamOrth_bl`), the
weak momentum identity bundled with Poincaré/Bessel shear bounds (`hWeakMomentum`), and
`1.445795 < Λ₁ < 1.445798`. The background-field energy identity, Pythagorean dissipation
split, pointwise bound `K > 0.89105`, and Joule dominance at `d = (K + 1/2)⁻¹` are proved in
`Theorem3Friction.lean` (separate explicit profile piece integrals stand there without a formal
identification with `blProfile` or `Qb`). -/
structure HartmannChannelFlow (V : Type*) [AddCommGroup V] [Module ℝ V] where
  Re : ℝ
  Ha : ℝ
  U_m : ℝ
  H : ℝ
  ν : ℝ
  Λ₁ : ℝ
  hRe : 0 < Re
  hHa : 0 ≤ Ha
  hUm : 0 < U_m
  hH : 0 < H
  hν : 0 < ν
  hRe_def : Re = U_m * H / ν
  /-- Certified Bessel eigenvalue bracket `Λ₁ = j₀₁² / 4 ∈ (1.445795, 1.445798)` (`EXT-8`). -/
  hΛ₁_lo : (1.445795 : ℝ) < Λ₁
  hΛ₁_hi : Λ₁ < (1.445798 : ℝ)
  /-- Symmetric positive semidefinite viscous + open-circuit Joule bilinear form `Q_b`. -/
  Qb : V → V → ℝ
  hQb_symm : ∀ x y, Qb x y = Qb y x
  hQb_add_left : ∀ x y z, Qb (x + y) z = Qb x z + Qb y z
  hQb_smul_left : ∀ (c : ℝ) x y, Qb (c • x) y = c * Qb x y
  hQb_nonneg : ∀ x, 0 ≤ Qb x x
  /-- Actual velocity field `u`, laminar Hartmann profile `U_H`, and family of boundary-layer
  profiles `U_δ` indexed by `d = δ/H ∈ (0, 1)`. -/
  u : V
  U_H : V
  U_bl : ℝ → V
  /-- Normalized pressure power `P = (U_m³ / (2 H)) f_turb` and turbulent friction factor. -/
  P : ℝ
  f_turb : ℝ
  hP_def : P = (U_m ^ 3 / (2 * H)) * f_turb
  /-- Leray–Hopf kinetic-energy inequality `Q_b(u, u) ≤ P` (no energy equality assumed!). -/
  hEnergy : Qb u u ≤ P
  /-- Laminar Hartmann dissipation `Q_b(U_H, U_H) = (U_m³ / (2 H)) f_lam(Re, Ha)`. -/
  hLamDiss : Qb U_H U_H = (U_m ^ 3 / (2 * H)) * f_lam Re Ha
  /-- Euler–Lagrange orthogonality of `U_H`: `Q_b(U_H, w) = 0` for any zero-flux perturbation
  `w = u - U_H` and `w = U_bl d - U_H`. -/
  hLamOrth_u : Qb U_H (u - U_H) = 0
  hLamOrth_bl : ∀ d ∈ Set.Ioo (0 : ℝ) 1, Qb U_H (U_bl d - U_H) = 0
  /-- Assumed viscous + Joule dissipation formula for `U_bl d` (explicit profile piece integrals
  are evaluated separately in `Theorem3Friction.lean`). -/
  hBlDiss : ∀ d ∈ Set.Ioo (0 : ℝ) 1,
      Qb (U_bl d) (U_bl d) = (U_m ^ 3 / (2 * H)) * (f_visc_bl Re d + f_joule_bl Re Ha d)
  /-- Weak momentum test identity (Step 3.1): for every convex combination
  `Φ = λ U_H + (1-λ) U_bl d` with fluctuation `v = u - Φ`, there are Reynolds-stress
  pairings `R_H` and `R_bl` obeying `P = Q_b(Φ, u) - (λ R_H + (1-λ) R_bl)` and the
  classical Poincaré (`EXT-1`) + Bessel (`EXT-8`) shear bounds. -/
  hWeakMomentum : ∀ (lam d : ℝ), lam ∈ Set.Icc (0 : ℝ) 1 → d ∈ Set.Ioo (0 : ℝ) 1 →
      let Φ : V := lam • U_H + (1 - lam) • U_bl d
      let v : V := u - Φ
      ∃ R_H R_bl : ℝ,
        P = Qb Φ u - (lam * R_H + (1 - lam) * R_bl) ∧
        2 * |R_H| ≤ (Re / Re_E Λ₁ Ha) * Qb v v ∧
        2 * |R_bl| ≤ ((2 * Real.sqrt 2 * Re / Real.pi ^ 2) * (d / (1 - d / 2))) * Qb v v

/-- Bessel function of the first kind `J₀(x) = ∑_{k=0}^∞ (-1)^k (x/2)^{2k} / (k!)²`. -/
def besselJ0 (x : ℝ) : ℝ :=
  ∑' k : ℕ, ((-1 : ℝ) ^ k * (x / 2) ^ (2 * k)) / ((Nat.factorial k : ℝ) ^ 2)

/-! ## 4. Theorem 4 (`thm:twod`) — Vertical-Velocity Crushing and No-Slip 2D-ization -/

/-- Instantaneous horizontal Fourier decomposition of `w` on `[-H, H]` for Theorem 4(a). -/
structure CrushingModalSnapshot (ι : Type*) where
  H : ℝ
  μ : ℝ
  σ : ℝ
  B0 : ℝ
  θ : ℝ
  hH : 0 < H
  hμ : 0 < μ
  hσ : 0 < σ
  hB0 : 0 < B0
  hθ : θ ∈ Set.Ico 0 (Real.pi / 2)
  /-- Nonzero horizontal wavenumber magnitudes `k_i > 0`. -/
  k : ι → ℝ
  hk : ∀ i, 0 < k i
  /-- Slicewise maximum squared amplitude `sup_{z ∈ [-H, H]} |ŵ_i(z)|² ≥ 0`. -/
  wSupSq : ι → ℝ
  hwSupSq : ∀ i, 0 ≤ wSupSq i
  /-- Volume-averaged squared amplitude `(1/(2H)) ∫_{-H}^H |ŵ_i(z)|² dz ≥ 0`. -/
  wVolSq : ι → ℝ
  hwVolSq : ∀ i, 0 ≤ wVolSq i
  /-- Vertical gradient squared average `(1/(2H)) ∫_{-H}^H |∂_z w̃_i(z)|² dz ≥ 0`. -/
  dwVolSq : ι → ℝ
  hdwVolSq : ∀ i, 0 ≤ dwVolSq i
  /-- Instantaneous total dissipation density `ε_inst ≥ 0`. -/
  ε_inst : ℝ
  hε : 0 ≤ ε_inst
  /-- Mean square cannot exceed supremum square: `wVolSq i ≤ wSupSq i`. -/
  hVolLeSup : ∀ i, wVolSq i ≤ wSupSq i
  /-- FTC identity for `w̃_i(±H) = 0`: `|ŵ_i(z₀)|² ≤ ∫_{-H}^H |w̃_i| |∂_z w̃_i| dz`,
  which by Cauchy–Schwarz gives `wSupSq i ≤ 2 H √(wVolSq i * dwVolSq i)`. -/
  hFTC : ∀ i, wSupSq i ≤ 2 * H * Real.sqrt (wVolSq i * dwVolSq i)
  /-- 1D Dirichlet Poincaré on `[-H, H]` (`EXT-1`): `(π² / (4 H²)) wVolSq i ≤ dwVolSq i`. -/
  hPoincare : ∀ i, (Real.pi ^ 2 / (4 * H ^ 2)) * wVolSq i ≤ dwVolSq i
  /-- Summability of modal amplitudes and dissipation shares. -/
  hSumSup : Summable wSupSq
  hSumVol : Summable wVolSq
  hSumDiss : Summable (fun i => μ * k i ^ 2 * wVolSq i + (σ * B0 ^ 2 * (Real.cos θ) ^ 2 / k i ^ 2) * dwVolSq i)
  /-- Viscous + unimodular Thomson Joule floor from Lemma 2.1 / Step 1.1:
  `∑_i (μ k_i² wVolSq_i + (σ B₀² cos²θ / k_i²) dwVolSq_i) ≤ ε_inst`. -/
  hDissFloor : (∑' i, (μ * k i ^ 2 * wVolSq i + (σ * B0 ^ 2 * (Real.cos θ) ^ 2 / k i ^ 2) * dwVolSq i)) ≤ ε_inst

/-- Scalar modal data and dissipation allocations from the Step 4.2 four-piece decomposition
for the conditional vertical-field (`θ = 0`) Theorem 4(b) reduction (no orthogonal velocity
decomposition is a field). Embeds a vertical-field `CrushingModalSnapshot` for `w` on its
allocated budget `wSnap.ε_inst`. -/
structure NoSlip2DizationSnapshot (ιw ιt : Type*) where
  H : ℝ
  μ : ℝ
  σ : ℝ
  B0 : ℝ
  hH : 0 < H
  hμ : 0 < μ
  hσ : 0 < σ
  hB0 : 0 < B0
  /-- Vertical-velocity modal snapshot (`θ = 0`) on the disjoint budget `ε_w_pol`. -/
  wSnap : CrushingModalSnapshot ιw
  hwH : wSnap.H = H
  hwμ : wSnap.μ = μ
  hwσ : wSnap.σ = σ
  hwB0 : wSnap.B0 = B0
  hwθ : wSnap.θ = 0
  /-- Nonzero horizontal wavenumbers `k_i > 0` for toroidal modes. -/
  k : ιt → ℝ
  hk : ∀ i, 0 < k i
  /-- Vertical cosine-mode index `m_i ≥ 1`, with `κ_i = m_i π / (2 H)`. -/
  m : ιt → ℕ
  hm : ∀ i, 1 ≤ m i
  /-- Toroidal 3D-departure modal energy `k_i² |ψ̂_{k_i, m_i}|² ≥ 0`. -/
  torMode : ιt → ℝ
  htorMode : ∀ i, 0 ≤ torMode i
  /-- Poloidal horizontal, mean-flow departure, and dissipation shares. -/
  uPolSq : ℝ
  uMeanSq : ℝ
  ε_J_pol : ℝ
  ε_J_tor : ℝ
  ε_J_0 : ℝ
  ε_tor : ℝ
  ε_tot : ℝ
  huPol : 0 ≤ uPolSq
  huMean : 0 ≤ uMeanSq
  hε_Jp : 0 ≤ ε_J_pol
  hε_Jt : 0 ≤ ε_J_tor
  hε_J0 : 0 ≤ ε_J_0
  hε_tor : 0 ≤ ε_tor
  /-- Poloidal horizontal Joule lower-bound inequality (Step 4.2 item 1):
  `σ B₀² ∑_i k_i⁻² dwVolSq_i ≤ ε_J_pol` and `uPolSq = (1 / (σ B₀²)) ε_J_pol`. -/
  hPolJoule : (∑' i, (σ * B0 ^ 2 / wSnap.k i ^ 2) * wSnap.dwVolSq i) ≤ ε_J_pol
  hPolSum : Summable (fun i => (σ * B0 ^ 2 / wSnap.k i ^ 2) * wSnap.dwVolSq i)
  hPolEq : uPolSq = (1 / (σ * B0 ^ 2)) * ε_J_pol
  /-- Exact open-circuit mean-flow identity (Step 4.2 item 2). -/
  hMeanEq : uMeanSq = (1 / (σ * B0 ^ 2)) * ε_J_0
  /-- Summability of toroidal modes and dissipation. -/
  hSumTor : Summable torMode
  hSumTorDiss : Summable (fun i =>
    (μ * (k i ^ 2 + ((m i : ℝ) * Real.pi / (2 * H)) ^ 2) +
      σ * B0 ^ 2 * ((m i : ℝ) * Real.pi / (2 * H)) ^ 2 /
        (k i ^ 2 + ((m i : ℝ) * Real.pi / (2 * H)) ^ 2)) * torMode i)
  hSumTorJoule : Summable (fun i =>
    (σ * B0 ^ 2 * ((m i : ℝ) * Real.pi / (2 * H)) ^ 2 /
      (k i ^ 2 + ((m i : ℝ) * Real.pi / (2 * H)) ^ 2)) * torMode i)
  /-- Assumed toroidal total and Joule dissipation inequalities (Step 4.2 item 3). -/
  hTorDiss : (∑' i, (μ * (k i ^ 2 + ((m i : ℝ) * Real.pi / (2 * H)) ^ 2) +
      σ * B0 ^ 2 * ((m i : ℝ) * Real.pi / (2 * H)) ^ 2 /
        (k i ^ 2 + ((m i : ℝ) * Real.pi / (2 * H)) ^ 2)) * torMode i) ≤ ε_tor
  hTorJoule : (∑' i, (σ * B0 ^ 2 * ((m i : ℝ) * Real.pi / (2 * H)) ^ 2 /
      (k i ^ 2 + ((m i : ℝ) * Real.pi / (2 * H)) ^ 2)) * torMode i) ≤ ε_J_tor
  /-- Disjoint total dissipation allocation (Step 4.2 item 4). -/
  hAllocTotal : wSnap.ε_inst + ε_tor ≤ ε_tot
  hAllocJoule : ε_J_pol + ε_J_tor + ε_J_0 ≤ ε_tot

/-! ## 5. Theorem 5 (`thm:obstacle`) — 3D Immersed-Body Drag and Torque -/

/-- Exact internal Thomson dual current `J_t(r) = (σ_K / 2) (Ω × B₀) × r` inside the
conducting sphere `B_R` (Step 5.4 item 2 / Theorem 5(d)(ii)). -/
def sphereEddyCurrent (σ_K : ℝ) (Ω B0 r : Vec3) : Vec3 :=
  (σ_K / 2) • cross3 (cross3 Ω B0) r

/-- Rigid-body rotational EMF `E_rot(r) = (Ω × r) × B₀` (Step 5.4 item 2). -/
def sphereRotEMF (Ω B0 r : Vec3) : Vec3 :=
  cross3 (cross3 Ω r) B0

/-- 2D planar streamfunction velocity field `u'_h = (∂_y Ψ, -∂_x Ψ, 0)` (Theorem 5(d)(i)). -/
def streamVel2D (dΨ_dx dΨ_dy : ℝ) : Vec3 :=
  WithLp.toLp 2 ![dΨ_dy, -dΨ_dx, 0]

/-- Gradient vector `(∂_x Ψ, ∂_y Ψ, 0)` of a 2D streamfunction `Ψ(x, y)`. -/
def grad2D (dΨ_dx dΨ_dy : ℝ) : Vec3 :=
  WithLp.toLp 2 ![dΨ_dx, dΨ_dy, 0]

/-- Sphere volume `V_K = (4/3) π R³`. -/
def sphereVol (R : ℝ) : ℝ := (4 / 3 : ℝ) * Real.pi * R ^ 3

/-- Exact Landau–Lifshitz internal eddy-current rotational torque floor
`(2π/15) σ_K ω B₀² R⁵ sin²α` (eq. `eq:t5_rot`). -/
def sphereTorqueFloor (σ_K ω B0 R α : ℝ) : ℝ :=
  (2 * Real.pi / 15) * σ_K * ω * B0 ^ 2 * R ^ 5 * (Real.sin α) ^ 2

end LiquidMetalMHD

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
    (Real.pi / (b - a)) ^ 2 * (∫ z in a..b, ‖f z‖ ^ 2) ≤ ∫ z in a..b, ‖f' z‖ ^ 2 := by sorry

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
      (1.44579648 : ℝ) < j01 ^ 2 / 4 ∧ j01 ^ 2 / 4 < 1.44579650) := by sorry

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
        S.W_wall_conj J_t = 0 ∧ ⟪J_t, E_star⟫ ^ 2 ≤ S.J_tot E_star * ‖J_t‖ ^ 2) := by sorry

/-- **Lemma 2.1 (Convexity):** `E_* ↦ J_tot(E_*)` is convex on `L` for any `PrimalDualSystem H L`
(weak lower semicontinuity of total dissipation in `u` is not formalized). -/
theorem lemma_2_1_convex {H L : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    (S : PrimalDualSystem H L) :
    ConvexOn ℝ Set.univ S.J_tot := by sorry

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
      Real.cos θ ^ 2 * ‖wtilde'‖ ^ 2 := by sorry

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
        ‖(Real.cos θ : ℂ) * w' z + Complex.I * ((kx * Real.sin θ : ℝ) : ℂ) * w_hat z‖ ^ 2 := by sorry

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
        8 / L_x ^ 2 + (4 / Real.sqrt 3) * (Real.sqrt Q / L_x)) := by sorry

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
      gradT2 * (gradU2 + Q * J_u) := by sorry

/-- **Theorem 1(a)(iii) (conditional):** Takes `M : RBMCModalBalance` and `hSub` to conclude
`Ra_c^FS(0) = (27/4) π⁴` and `M.Nu = 1` (separate unconditional onset proof is `Ra_c_FS_zero`). -/
theorem theorem_1_a_iii {ι : Type*} (M : RBMCModalBalance ι)
    (hSub : M.Ra ≤ Ra_c_FS (Q_eff M.Q M.θ)) :
    Ra_c_FS 0 = (27 / 4 : ℝ) * Real.pi ^ 4 ∧ M.Nu = 1 := by sorry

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
      δ ≤ Real.sqrt (480 * Real.pi ^ 4 * b) * Ra ^ (-(1 : ℝ) / 2)) := by sorry

/-- **Theorem 1(b)(i) (conditional):** Given `hLockout` and `hBL`, chooses `δ` to prove the
vertical-field Nusselt ceiling and supercritical branch selection. -/
theorem theorem_1_b_i {Ra Q Nu : ℝ} (hRa : 0 < Ra) (hQ : 0 < Q) (hNu : 1 ≤ Nu)
    (hLockout : Ra ≤ Ra_c_FS Q → Nu = 1)
    (hBL : ∀ δ ∈ Ioc (0 : ℝ) 1,
      Nu ≤ 1 / δ + (Ra * δ ^ ((3 : ℝ) / 2) / (2 * Real.sqrt 15 * Q ^ ((3 : ℝ) / 4))) * Nu) :
    Nu ≤ max 1 ((2 / (15 : ℝ) ^ ((1 : ℝ) / 3)) * Ra ^ ((2 : ℝ) / 3) * Q ^ (-(1 : ℝ) / 2)) ∧
    (Ra_c_FS Q < Ra →
      Nu ≤ (2 / (15 : ℝ) ^ ((1 : ℝ) / 3)) * Ra ^ ((2 : ℝ) / 3) * Q ^ (-(1 : ℝ) / 2)) := by sorry

/-- **Theorem 1(b)(i):** For `0 < αm < αp`, proves `0 < M₀₁ < M₀₀` and `0 ≤ M₀₀ h_B(z') - M₀₁ h_B(1-z')`
on `[0, 1]` (see `theorem_1_b_i_strict_green_comparison` for the full `0 < G_NS < G_FS` proof). -/
theorem theorem_1_b_i_green_comparison {αp αm : ℝ} (hαm : 0 < αm) (hlt : αm < αp) :
    0 < greenM01 αp αm ∧ greenM01 αp αm < greenM00 αp αm ∧
    ∀ z' ∈ Icc (0 : ℝ) 1,
      0 ≤ greenM00 αp αm * hB αp αm z' - greenM01 αp αm * hB αp αm (1 - z') := by sorry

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
    0 < greenNS αp αm z z' ∧ greenNS αp αm z z' < greenFS αp αm z z' := by sorry

/-- **Remark 1.1 (`rem:two_ceilings`):** Exact crossover between the `Pr = ∞` vertical ceiling
`(2 / 15^{1/3}) Ra^{2/3} Q^{-1/2}` and oblique ceiling `1 + (√2 / π^{5/2}) Ra Q^{-3/4}`:
the oblique ceiling is strictly smaller for `1.66 ≤ Ra Q^{-3/4} ≤ 971`, and the vertical
ceiling is strictly smaller for `972 ≤ Ra Q^{-3/4}`. -/
theorem remark_1_1_crossover {Ra Q : ℝ} (hRa : 0 < Ra) (hQ : 0 < Q) :
    let x := Ra * Q ^ (-(3 : ℝ) / 4)
    let C_vert := (2 / (15 : ℝ) ^ ((1 : ℝ) / 3)) * Ra ^ ((2 : ℝ) / 3) * Q ^ (-(1 : ℝ) / 2)
    let C_obliq := 1 + (Real.sqrt 2 / Real.pi ^ ((5 : ℝ) / 2)) * Ra * Q ^ (-(3 : ℝ) / 4)
    ((1.66 : ℝ) ≤ x → x ≤ 971 → C_obliq < C_vert) ∧
    ((972 : ℝ) ≤ x → C_vert < C_obliq) := by sorry

/-- **Theorem 1(b)(ii) (conditional):** Given `hBg`, chooses `δ` to prove the oblique-tilt ceiling. -/
theorem theorem_1_b_ii {Ra Q θ Nu : ℝ}
    (hRa : 0 < Ra) (hQ : 0 < Q) (hθ : θ ∈ Ico 0 (Real.pi / 2))
    (hBg : ∀ δ ∈ Ioc (0 : ℝ) (1 / 2),
      2 * Real.sqrt 2 * δ * Ra / (Real.pi ^ ((5 : ℝ) / 2) * (Q_eff Q θ) ^ ((3 : ℝ) / 4)) ≤ 1 →
      Nu - 1 ≤ 1 / (2 * δ) - 1) :
    Nu - 1 ≤ (Real.sqrt 2 / Real.pi ^ ((5 : ℝ) / 2)) * Ra * (Q_eff Q θ) ^ (-(3 : ℝ) / 4) := by sorry

/-- **Theorem 1(b)(ii) (conditional modal):** Bounded-operator Heinz–Löwner estimate on
`ObliquePoloidalMode H` (arbitrary `ψ_δ, θ_b`, assumed `hFormDom, hBL, hGlob`; not linked to `hBg`). -/
theorem theorem_1_b_ii_modal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (M : ObliquePoloidalMode H) :
    (M.Ra * M.k ^ 2 / M.δ) * |⟪M.ψ_δ, M.A_inv M.θ_b⟫| ≤
      (2 * Real.sqrt 2 * M.δ * M.Ra / (Real.pi ^ ((5 : ℝ) / 2) * M.Qeff ^ ((3 : ℝ) / 4))) * M.E_k := by sorry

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
    Nu ≤ max 1 ((2 ^ ((5 : ℝ) / 3) / (15 : ℝ) ^ ((1 : ℝ) / 3)) * Ra ^ ((2 : ℝ) / 3) * Q ^ (-(1 : ℝ) / 2)) := by sorry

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
      D_fun x_star / Q_vol ^ 2 = R_Stokes) := by sorry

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
      R c_ins ≤ R c ∧ R c ≤ R c_perf) := by sorry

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
      R c_ins ≤ R c ∧ R c ≤ R c_perf) := by sorry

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
    fringeInsulatingFloor σ B0 U a b Ha L_f L_0 L_eff δ ≤ ΔP_eff := by sorry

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
      fringeInsulatingFloor σ B0 U a b Ha L_f L_0 L_eff δ := by sorry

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
    fringeConductingFloor σ B0 U a c_S L_f L_0 ≤ ΔP_eff := by sorry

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
    huntC1 ≤ (0.9269 : ℝ) ∧ huntC2 ≤ (0.3607 : ℝ) := by sorry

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
    (3 * a / Δ) * (max 0 (1 - huntEta a b Ha Δ)) ^ 2 ≤ uSqAvg / U ^ 2 := by sorry

/-- **Theorem 2(d)(ii) (arithmetic):** Pure-arithmetic strip `Δ = 8 b Ha^{-1/2}` certification
of `η(Δ) ≤ 1/2` and both overshoot prefactors for `Ha ≥ max(64(b/a)², 1600(a/b)²)`. -/
theorem theorem_2_d_ii_explicit_strip {a b Ha : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hHa : max (64 * (b / a) ^ 2) (1600 * (a / b) ^ 2) ≤ Ha) :
    let Δ := 8 * b * Ha ^ (-(1 : ℝ) / 2)
    Δ ∈ Ioc (0 : ℝ) a ∧
    huntEta a b Ha Δ ≤ 1 / 2 ∧
    (1 / 8 : ℝ) * (a / b) * Ha ^ ((1 : ℝ) / 2) ≤ (2 * a / Δ) * max 0 (1 - huntEta a b Ha Δ) ∧
    (3 / 32 : ℝ) * (a / b) * Ha ^ ((1 : ℝ) / 2) ≤
      (3 * a / Δ) * (max 0 (1 - huntEta a b Ha Δ)) ^ 2 := by sorry

/-- **Theorem 2(d)(iii) (Conditional conducting-sidewall converse lower bound):** For
`σ, B₀, a, b, c_S > 0`, proves the conducting-sidewall dissipation lower bound given `hDual`
(giving an `Ha²` lower bound for fixed positive flux, geometry, viscosity, fluid conductivity,
and conductance ratio `c_S`). -/
theorem theorem_2_d_iii {σ B0 Q_vol a b c_S D_cond : ℝ}
    (hσ : 0 < σ) (hB0 : 0 < B0) (ha : 0 < a) (hb : 0 < b) (hcS : 0 < c_S)
    (hDual : (B0 * Q_vol) ^ 2 ≤ D_cond * ((4 * a * b + 4 * b ^ 3 / (3 * a * c_S)) / σ)) :
    huntConverseCoeff a b c_S * (σ * B0 ^ 2 * Q_vol ^ 2 / (4 * a * b)) ≤ D_cond := by sorry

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
    (0.89105 : ℝ) < K := by sorry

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
        (6 * Real.sqrt 2 / Real.pi ^ 2) * Re_E Λ₁ Ha_star ≤ hartmannK Λ₁ Re Ha) := by sorry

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
          (27 * Real.sqrt 2 / Real.pi ^ 2 + ε) * (max 0 (1 - Re_E F.Λ₁ F.Ha / F.Re)) ^ 2) := by sorry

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
        F.f_turb ≤ f_lam F.Re F.Ha + 4 * Real.sqrt 2 / Real.pi ^ 2 + ε) := by sorry

/-! ## Theorem 4 (`thm:twod`) — Vertical Velocity and Departure from Two-Dimensional Flow -/

/-- **Theorem 4(a) (Conditional instantaneous modal vertical-velocity crushing bounds):**
Given `CrushingModalSnapshot ι`, proves the instantaneous modal slicewise (`1/2`) and
volume-averaged (`1/π`) crushing bounds (see `theorem_4_a_C1` for `C¹` modes discharging
`hVolLeSup`, `hFTC`, and `hPoincare` without those snapshot hypotheses). -/
theorem theorem_4_a {ι : Type*} (S : CrushingModalSnapshot ι) :
    let Ha := S.B0 * S.H * Real.sqrt (S.σ / S.μ)
    (∑' i, S.wSupSq i) ≤ (S.H ^ 2 / (S.μ * Ha * Real.cos S.θ)) * S.ε_inst ∧
    (∑' i, S.wVolSq i) ≤ (S.H ^ 2 / (Real.pi * S.μ * Ha * Real.cos S.θ)) * S.ε_inst := by sorry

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
      (H ^ 2 / (Real.pi * μ * Ha * Real.cos θ)) * ε_inst := by sorry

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
      (∑' i, S.wVolSq i) = (S.H ^ 2 / (Real.pi * S.μ * Ha * Real.cos S.θ)) * S.ε_inst) := by sorry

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
        (1 + 4 * S.H ^ 2 * K ^ 2 / Real.pi ^ 2) * (S.H ^ 2 / (S.μ * Ha ^ 2)) * S.ε_tot) := by sorry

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
      (1 - lam) * F_Stokes c₁ + lam * F_Stokes c₂ ≤ F_Stokes c_mix) := by sorry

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
      (1 - lam) * F_Stokes c₁ + lam * F_Stokes c₂ ≤ F_Stokes c_mix) := by sorry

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
    (∀ τ₀ : ℝ, (∀ t > 0, τ_Stokes_t t = τ₀) → τ₀ ≤ τ_D) := by sorry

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
      (1 - lam) * τ_orbit c₁ + lam * τ_orbit c₂ ≤ τ_orbit c_mix) := by sorry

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
    2 * Real.sqrt (μ * σ) * B0 * U * A_max ≤ F_D := by sorry

/-- **Theorem 5(b)(ii) (Flat-disk drag floor from supplied half-space floors):** For
`μ, σ, U > 0` and `B₀ ≥ 0`, sums supplied upper and lower half-space dissipation floors
`hUpper`, `hLower`, combines with `hEnergy`, and divides by `U`. -/
theorem theorem_5_b_ii {μ σ B0 U F_D D_plus D_minus areaD : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (hB0 : 0 ≤ B0) (hU : 0 < U)
    (hEnergy : D_plus + D_minus ≤ F_D * U)
    (hUpper : Real.sqrt (μ * σ) * B0 * U ^ 2 * areaD ≤ D_plus)
    (hLower : Real.sqrt (μ * σ) * B0 * U ^ 2 * areaD ≤ D_minus) :
    2 * Real.sqrt (μ * σ) * B0 * U * areaD ≤ F_D := by sorry

/-- **Theorem 5(c) (Abstract infimum domain monotonicity):** For nonempty `X₂`, `U > 0`, and
nonnegative `D₁`, proves `sInf (Set.range D₁) / U ≤ sInf (Set.range D₂) / U` given a
dissipation-nonincreasing map `embed` and `hLe` (geometric/conductivity criteria (i)–(ii) for
`K₁ ⊆ K₂` are not formalized). -/
theorem theorem_5_c {X₁ X₂ : Type*} [Nonempty X₂]
    {U : ℝ} (hU : 0 < U) (D₁ : X₁ → ℝ) (D₂ : X₂ → ℝ) (hD₁_nn : ∀ x, 0 ≤ D₁ x)
    (embed : X₂ → X₁) (hLe : ∀ x : X₂, D₁ (embed x) ≤ D₂ x) :
    sInf (Set.range D₁) / U ≤ sInf (Set.range D₂) / U := by sorry

/-- **Theorem 5(d)(i)–(ii):** Algebraic 2D streamfunction cancellation in `ℝ³` and curl components
of the linear rotational EMF from basis-vector values (no cylinder BVP or Galilean transform). -/
theorem theorem_5_d_i (σ B0 dΨ_dx dΨ_dy : ℝ) (Ω B0_vec : Vec3) :
    (cross3 (streamVel2D dΨ_dx dΨ_dy) (B0 • ezVec) = (-B0) • grad2D dΨ_dx dΨ_dy ∧
     σ • (-((-B0) • grad2D dΨ_dx dΨ_dy) + cross3 (streamVel2D dΨ_dx dΨ_dy) (B0 • ezVec)) = 0) ∧
    WithLp.toLp 2
      ![(sphereRotEMF Ω B0_vec eyVec) 2 - (sphereRotEMF Ω B0_vec ezVec) 1,
        (sphereRotEMF Ω B0_vec ezVec) 0 - (sphereRotEMF Ω B0_vec exVec) 2,
        (sphereRotEMF Ω B0_vec exVec) 1 - (sphereRotEMF Ω B0_vec eyVec) 0] =
      cross3 Ω B0_vec := by sorry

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
      (1 / 10 : ℝ) * σ_K * ω * B0 ^ 2 * sphereVol R * R ^ 2 * (Real.sin α) ^ 2 := by sorry

/-- **Theorem 5(d)(ii) (Conditional `σ_K → ∞` linear torque lower bound and divergence):**
Given the uniform linear power floor `hFloor` for all `σ_K > 0` at fixed `R, ω > 0` and
`Ω × B₀ ≠ 0`, proves linear lower growth of `τ_D` and divergence of `τ_D ω` and `τ_D` to `+∞`
(see `theorem_5_d_ii_divergence_thomson` for the direct 3D-ball Thomson-integral version). -/
theorem theorem_5_d_ii_divergence {R ω : ℝ} {Ω B0_vec : Vec3}
    (hR : 0 < R) (hω : 0 < ω) (hCross : cross3 Ω B0_vec ≠ 0)
    (τ_D : ℝ → ℝ)
    (hFloor : ∀ σ_K > 0, (2 * Real.pi / 15) * σ_K * R ^ 5 * ‖cross3 Ω B0_vec‖ ^ 2 ≤ τ_D σ_K * ω) :
    (∀ σ_K > 0, ((2 * Real.pi / 15) * R ^ 5 * ‖cross3 Ω B0_vec‖ ^ 2 / ω) * σ_K ≤ τ_D σ_K) ∧
    Tendsto (fun σ_K => τ_D σ_K * ω) atTop atTop ∧ Tendsto τ_D atTop atTop := by sorry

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
    Tendsto (fun σ_K => τ_D σ_K * ω) atTop atTop ∧ Tendsto τ_D atTop atTop := by sorry

end LiquidMetalMHD.Paper
