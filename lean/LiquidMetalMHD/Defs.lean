-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-!
# LiquidMetalMHD.Defs — Trust-Surface Definitions for the paper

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
