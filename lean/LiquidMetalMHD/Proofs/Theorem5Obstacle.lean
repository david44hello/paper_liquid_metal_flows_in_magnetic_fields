-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LiquidMetalMHD.Defs
public import LiquidMetalMHD.Proofs.Lemma21PrimalDual

/-!
# LiquidMetalMHD.Proofs.Theorem5Obstacle — Standalone Algebra/Integration and Conditional Reductions for Theorem 5

Proves standalone algebraic/integration results and conditional reductions drawn from
**Theorem 5 (`thm:obstacle`)** of version 1 of the paper (full PDE obstacle realization, slice
derivations, geometric criteria (i)–(ii), cylinder BVP, and vacuum attainment remain open in Lean):
- **Part (a):** Conditional trajectory-averaged translation drag floor (given `hEnergy`) plus
  abstract infimum monotonicity/concavity; conditional orbit-averaged rotation torque floor for
  `ω > 0` along any sequence `T_k > 0` with convergent integrable averages (`T_k → ∞` is not
  required by Lean; given `hEnergy` and `hInst`).
- **Part (b):** Conditional scalar AM–GM and `ε ↓ 0` Ludford reduction given `hEnergy` and
  the paper-derived averaged maximal-area hypothesis `hStampacchia` (3D Lipschitz obstacles,
  slices, and essential suprema are not defined in Lean), and flat-disk sum from supplied
  half-space floors `hUpper`, `hLower`.
- **Part (c):** Abstract infimum monotonicity given a dissipation-nonincreasing map `embed`
  and `hLe` (geometric/conductivity criteria (i)–(ii) for `K₁ ⊆ K₂` are not formalized).
- **Part (d):** Algebraic cancellation for a 2D streamfunction gradient written in `ℝ³`, curl
  components of the linear rotational EMF computed from values at the basis vectors, literal
  3D Lebesgue integration over `Metric.ball (0 : Vec3) R` (`R ≥ 0`), conditional conducting-sphere
  torque floor (`σ_K, R, ω > 0`) given `hCross` and `hThomson`, and conditional linear lower
  bound and divergence as `σ_K → ∞` given `hFloor`.
-/

@[expose] public section

noncomputable section

namespace LiquidMetalMHD

open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace BigOperators

/-! ## Part (a): Finite-Re Floors and Conductivity Monotonicity / Concavity -/

/-- **Theorem 5(a)(i) — Pure translation finite-`Re` floor and conductivity monotonicity/concavity:**
for any admissible trajectory `v : ℝ → X` whose instantaneous dissipation `t ↦ D_tot (v t) c₀`
is integrable on `(0, T_k]` (`T_k > 0`) with long-time average `D_avg ≤ F_D * U`, instantaneous
minimization plus linear time averaging proves `F_D^Stokes(c₀) ≤ F_D`, and `F_D^Stokes` is
monotone nondecreasing and concave in conductivity data `c` whenever `D_tot` is pointwise
ordered and affine. -/
theorem theorem5_part_a_translation {X C : Type*} [Nonempty X]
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
      (1 - lam) * F_Stokes c₁ + lam * F_Stokes c₂ ≤ F_Stokes c_mix) := by
  intro F_Stokes
  have hBdd : BddBelow (Set.range fun x => D_tot x c₀) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; exact hD_nonneg x c₀⟩
  have hInstFloor : sInf (Set.range fun x => D_tot x c₀) ≤ D_avg := by
    refine ge_of_tendsto hAvg (Eventually.of_forall fun k => ?_)
    have hTk : 0 < T k := hT k
    have hconst_int : IntegrableOn (fun _ : ℝ => sInf (Set.range fun x => D_tot x c₀))
        (Ioc 0 (T k)) volume :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
    have hpt : ∀ t ∈ Ioc 0 (T k), sInf (Set.range fun x => D_tot x c₀) ≤ D_tot (v t) c₀ :=
      fun t _ => csInf_le hBdd ⟨v t, rfl⟩
    have hint_le : (∫ _ in Ioc 0 (T k), sInf (Set.range fun x => D_tot x c₀)) ≤
        ∫ t in Ioc 0 (T k), D_tot (v t) c₀ :=
      setIntegral_mono_on hconst_int (hInt k) measurableSet_Ioc hpt
    have hconst_eq : (∫ _ in Ioc 0 (T k), sInf (Set.range fun x => D_tot x c₀)) =
        T k * sInf (Set.range fun x => D_tot x c₀) := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ T k - 0), sub_zero, smul_eq_mul]
    rw [hconst_eq] at hint_le
    rw [le_div_iff₀ hTk]
    linarith
  obtain ⟨hMono, hConc⟩ := infimum_mono_and_concave D_tot hD_nonneg
  refine ⟨?_, ?_, ?_⟩
  · dsimp [F_Stokes]
    rw [div_le_iff₀ hU]
    linarith
  · intro c₁ c₂ hle
    exact div_le_div_of_nonneg_right (hMono c₁ c₂ hle) hU.le
  · intro c₁ c₂ c_mix lam hlam haff
    dsimp [F_Stokes]
    have h1 := hConc c₁ c₂ c_mix lam hlam haff
    have hdiv := div_le_div_of_nonneg_right h1 hU.le
    have hlhs : ((1 - lam) * sInf (Set.range fun x => D_tot x c₁) +
        lam * sInf (Set.range fun x => D_tot x c₂)) / U =
        (1 - lam) * (sInf (Set.range fun x => D_tot x c₁) / U) +
        lam * (sInf (Set.range fun x => D_tot x c₂) / U) := by ring
    linarith

/-- **Theorem 5(a)(ii) — Conditional orbit-averaged rotation torque floor:**
for `ω > 0` and any sequence `T_k > 0` for which both integrable averages converge (`T_k → ∞` is
not required by Lean), given `hEnergy : D_avg ≤ τ_D * ω` and `hInst : ∀ t > 0, τ_Stokes_t t * ω ≤ D_inst t`,
proves `τ_orbit ≤ τ_D` and `τ₀ ≤ τ_D` when `τ_Stokes_t` is constant (rotational conductivity
monotonicity/concavity is not stated separately). -/
theorem theorem5_part_a_rotation {ω τ_D D_avg τ_orbit : ℝ} (hω : 0 < ω)
    (T : ℕ → ℝ) (hT : ∀ k, 0 < T k)
    (D_inst τ_Stokes_t : ℝ → ℝ)
    (hD_int : ∀ k, IntegrableOn D_inst (Ioc 0 (T k)) volume)
    (hτ_int : ∀ k, IntegrableOn τ_Stokes_t (Ioc 0 (T k)) volume)
    (hD_avg : Tendsto (fun k => (∫ t in Ioc 0 (T k), D_inst t) / T k) atTop (nhds D_avg))
    (hτ_avg : Tendsto (fun k => (∫ t in Ioc 0 (T k), τ_Stokes_t t) / T k) atTop (nhds τ_orbit))
    (hEnergy : D_avg ≤ τ_D * ω)
    (hInst : ∀ t > 0, τ_Stokes_t t * ω ≤ D_inst t) :
    τ_orbit ≤ τ_D ∧
    (∀ τ₀ : ℝ, (∀ t > 0, τ_Stokes_t t = τ₀) → τ₀ ≤ τ_D) := by
  have hStep : ∀ k, ((∫ t in Ioc 0 (T k), τ_Stokes_t t) / T k) * ω ≤
      (∫ t in Ioc 0 (T k), D_inst t) / T k := by
    intro k
    have hTk : 0 < T k := hT k
    have hint_le : (∫ t in Ioc 0 (T k), τ_Stokes_t t) * ω ≤ ∫ t in Ioc 0 (T k), D_inst t := by
      rw [← integral_mul_const]
      exact setIntegral_mono_on ((hτ_int k).mul_const ω) (hD_int k) measurableSet_Ioc
        (fun t ht => hInst t ht.1)
    have hL : ((∫ t in Ioc 0 (T k), τ_Stokes_t t) / T k) * ω =
        ((∫ t in Ioc 0 (T k), τ_Stokes_t t) * ω) / T k := by ring
    rw [hL]
    exact div_le_div_of_nonneg_right hint_le hTk.le
  have hlim : τ_orbit * ω ≤ D_avg :=
    le_of_tendsto_of_tendsto (hτ_avg.mul_const ω) hD_avg (Eventually.of_forall hStep)
  have hle : τ_orbit ≤ τ_D := le_of_mul_le_mul_right (le_trans hlim hEnergy) hω
  refine ⟨hle, fun τ₀ hconst => ?_⟩
  have hτ_const : ∀ k, (∫ t in Ioc 0 (T k), τ_Stokes_t t) / T k = τ₀ := by
    intro k
    have hTk : 0 < T k := hT k
    have hEq : ∫ t in Ioc 0 (T k), τ_Stokes_t t = T k * τ₀ := by
      rw [setIntegral_congr_fun measurableSet_Ioc (fun t ht => hconst t ht.1),
        setIntegral_const, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ T k - 0), sub_zero, smul_eq_mul]
    rw [hEq, mul_div_cancel_left₀ τ₀ hTk.ne']
  have hEq_lim : τ_orbit = τ₀ :=
    tendsto_nhds_unique hτ_avg (tendsto_const_nhds.congr fun k => (hτ_const k).symm)
  linarith

/-! ## Part (b): Universal Finite-Re Aligned Ludford-Column Drag Floor (`eq:t5_ludford`) -/

/-- **Theorem 5(b)(i) — Conditional scalar Ludford-column drag reduction (`eq:t5_ludford`):**
for `μ, σ, U > 0` and `B₀, A_max ≥ 0`, given `hEnergy` and the paper-derived averaged
maximal-area Stampacchia–Thomson inequalities `hStampacchia`, proves `2 √(μ σ) B₀ U A_max ≤ F_D`
via AM–GM and `ε ↓ 0` (the paper works slicewise before taking the essential supremum and
averaging; 3D Lipschitz obstacles, slices, and essential suprema are not defined in Lean). -/
theorem theorem5_part_b_i_ludford_drag_floor
    {μ σ B0 U F_D D_avg A_max : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (hB0 : 0 ≤ B0) (hU : 0 < U)
    (hEnergy : D_avg ≤ F_D * U)
    (hStampacchia : ∀ ε ∈ Ioo (0 : ℝ) U,
      ∃ G_ε J_ε Q_ε : ℝ,
        0 ≤ G_ε ∧ 0 ≤ J_ε ∧ 0 ≤ Q_ε ∧
        μ * G_ε + J_ε ≤ D_avg ∧
        (B0 * Q_ε) ^ 2 ≤ J_ε * (G_ε / σ) ∧
        (U - ε) ^ 2 * A_max ≤ Q_ε)
    (hAmax : 0 ≤ A_max) :
    2 * Real.sqrt (μ * σ) * B0 * U * A_max ≤ F_D := by
  -- First show `2 √(μ σ) B₀ (U - ε)² A_max ≤ D_avg` for every `ε ∈ (0, U)`
  have hEps : ∀ ε ∈ Ioo (0 : ℝ) U, 2 * Real.sqrt (μ * σ) * B0 * (U - ε) ^ 2 * A_max ≤ D_avg := by
    intro ε hε
    obtain ⟨G_ε, J_ε, Q_ε, hG, hJ, hQ, hDiss, hCS, hArea⟩ := hStampacchia ε hε
    have hAMGM : 2 * Real.sqrt (μ * σ) * B0 * Q_ε ≤ μ * G_ε + J_ε := by
      have hsq : 0 ≤ (Real.sqrt (μ * G_ε) - Real.sqrt J_ε) ^ 2 := sq_nonneg _
      rw [sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt hJ,
        mul_assoc (2 : ℝ), ← Real.sqrt_mul (by positivity)] at hsq
      have hprod : (Real.sqrt (μ * σ) * B0 * Q_ε) ^ 2 ≤ (μ * G_ε) * J_ε := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hCS (by positivity : 0 ≤ μ * σ)
        have hR : μ * σ * (J_ε * (G_ε / σ)) = μ * G_ε * J_ε := by
          have hσne : σ ≠ 0 := hσ.ne'; field_simp
        have hL : μ * σ * (B0 * Q_ε) ^ 2 = μ * σ * B0 ^ 2 * Q_ε ^ 2 := by ring
        linarith
      have hsqrt_le : Real.sqrt (μ * σ) * B0 * Q_ε ≤ Real.sqrt (μ * G_ε * J_ε) :=
        Real.le_sqrt_of_sq_le hprod
      linarith
    have hMono : 2 * Real.sqrt (μ * σ) * B0 * ((U - ε) ^ 2 * A_max) ≤
        2 * Real.sqrt (μ * σ) * B0 * Q_ε :=
      mul_le_mul_of_nonneg_left hArea (by positivity)
    linarith
  -- Pass to the limit `ε ↓ 0`
  have hD_floor : 2 * Real.sqrt (μ * σ) * B0 * U ^ 2 * A_max ≤ D_avg := by
    by_contra hlt
    push Not at hlt
    set δ := 2 * Real.sqrt (μ * σ) * B0 * U ^ 2 * A_max - D_avg
    have hδ : 0 < δ := by linarith
    -- For `ε ∈ (0, U)`, `(U - ε)² = U² - 2 U ε + ε² ≥ U² - 2 U ε`.
    let C : ℝ := 2 * Real.sqrt (μ * σ) * B0 * A_max
    have hC_nn : 0 ≤ C := by positivity
    by_cases hC0 : C = 0
    · have h0 : 2 * Real.sqrt (μ * σ) * B0 * U ^ 2 * A_max = 0 := by
        have : 2 * Real.sqrt (μ * σ) * B0 * U ^ 2 * A_max = C * U ^ 2 := by dsimp [C]; ring
        rw [this, hC0, zero_mul]
      have h1 := hEps (U / 2) ⟨half_pos hU, half_lt_self hU⟩
      have h2 : 2 * Real.sqrt (μ * σ) * B0 * (U - U / 2) ^ 2 * A_max = 0 := by
        have : 2 * Real.sqrt (μ * σ) * B0 * (U - U / 2) ^ 2 * A_max = C * (U - U / 2) ^ 2 := by
          dsimp [C]; ring
        rw [this, hC0, zero_mul]
      linarith
    · have hC_pos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hC0)
      let ε := min (U / 2) (δ / (4 * C * U))
      have hε_pos : 0 < ε := lt_min (half_pos hU) (by positivity)
      have hε_lt : ε < U := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hU)
      have hε_le : ε ≤ δ / (4 * C * U) := min_le_right _ _
      have hbound := hEps ε ⟨hε_pos, hε_lt⟩
      have hdiff : 2 * Real.sqrt (μ * σ) * B0 * (U - ε) ^ 2 * A_max = C * (U - ε) ^ 2 := by
        dsimp [C]; ring
      have hdiff0 : 2 * Real.sqrt (μ * σ) * B0 * U ^ 2 * A_max = C * U ^ 2 := by
        dsimp [C]; ring
      have h2CU : 2 * C * U * ε ≤ δ / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hε_le (by positivity : 0 ≤ 2 * C * U)
        have h2 : 2 * C * U * (δ / (4 * C * U)) = δ / 2 := by
          have : 4 * C * U ≠ 0 := by positivity
          field_simp; ring
        linarith
      nlinarith [sq_nonneg ε]
  have hmul : (2 * Real.sqrt (μ * σ) * B0 * U * A_max) * U ≤ F_D * U := by
    have : (2 * Real.sqrt (μ * σ) * B0 * U * A_max) * U =
        2 * Real.sqrt (μ * σ) * B0 * U ^ 2 * A_max := by ring
    linarith
  exact le_of_mul_le_mul_right hmul hU

/-- **Theorem 5(b)(ii) — Flat-disk drag floor from supplied half-space floors:**
for `μ, σ, U > 0` and `B₀ ≥ 0`, sums supplied upper and lower half-space dissipation floors
`hUpper`, `hLower`, combines with `hEnergy`, and divides by `U`. -/
theorem theorem5_part_b_ii_flat_disk_drag_floor
    {μ σ B0 U F_D D_plus D_minus areaD : ℝ}
    (_hμ : 0 < μ) (_hσ : 0 < σ) (_hB0 : 0 ≤ B0) (hU : 0 < U)
    (hEnergy : D_plus + D_minus ≤ F_D * U)
    (hUpper : Real.sqrt (μ * σ) * B0 * U ^ 2 * areaD ≤ D_plus)
    (hLower : Real.sqrt (μ * σ) * B0 * U ^ 2 * areaD ≤ D_minus) :
    2 * Real.sqrt (μ * σ) * B0 * U * areaD ≤ F_D := by
  have hmul : (2 * Real.sqrt (μ * σ) * B0 * U * areaD) * U ≤ F_D * U := by nlinarith
  exact le_of_mul_le_mul_right hmul hU

/-! ## Part (c): Abstract Infimum Domain Monotonicity -/

/-- **Theorem 5(c) — Abstract infimum domain monotonicity:**
for nonempty `X₂`, `U > 0`, and nonnegative `D₁`, given a dissipation-nonincreasing map
`embed : X₂ → X₁` with `D₁ (embed x) ≤ D₂ x`, proves `sInf (Set.range D₁) / U ≤ sInf (Set.range D₂) / U`
(the paper's geometric/conductivity criteria (i)–(ii) for `K₁ ⊆ K₂` are not formalized). -/
theorem theorem5_part_c_domain_monotonicity {X₁ X₂ : Type*} [Nonempty X₂]
    {U : ℝ} (hU : 0 < U)
    (D₁ : X₁ → ℝ) (D₂ : X₂ → ℝ) (hD₁_nn : ∀ x, 0 ≤ D₁ x)
    (embed : X₂ → X₁) (hLe : ∀ x : X₂, D₁ (embed x) ≤ D₂ x) :
    sInf (Set.range D₁) / U ≤ sInf (Set.range D₂) / U := by
  apply div_le_div_of_nonneg_right _ hU.le
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  have hBdd : BddBelow (Set.range D₁) := ⟨0, by rintro _ ⟨y, rfl⟩; exact hD₁_nn y⟩
  exact le_trans (csInf_le hBdd ⟨embed x, rfl⟩) (hLe x)

/-! ## Part (d): Algebraic 2D Cancellation, Rotational EMF Curl Components, and Conducting-Sphere Torque Floor -/

/-- **Theorem 5(d)(i) — Algebraic cancellation for a 2D streamfunction gradient written in `ℝ³`:**
for `u'_h = (∂_y Ψ, -∂_x Ψ, 0)` and `B₀ e_z`, `u'_h × (B₀ e_z) = -B₀ (∂_x Ψ, ∂_y Ψ, 0)` and
`σ • (-((-B₀) • grad2D) + u'_h × (B₀ e_z)) = 0` (no cylinder BVP or Galilean transformation
is formalized). -/
theorem theorem5_part_d_i_zero_joule_2d_streamfunction (σ B0 dΨ_dx dΨ_dy : ℝ) :
    cross3 (streamVel2D dΨ_dx dΨ_dy) (B0 • ezVec) = (-B0) • grad2D dΨ_dx dΨ_dy ∧
    σ • (-((-B0) • grad2D dΨ_dx dΨ_dy) + cross3 (streamVel2D dΨ_dx dΨ_dy) (B0 • ezVec)) = 0 := by
  have hcross : cross3 (streamVel2D dΨ_dx dΨ_dy) (B0 • ezVec) = (-B0) • grad2D dΨ_dx dΨ_dy := by
    ext i
    fin_cases i <;> simp [cross3, streamVel2D, grad2D, ezVec, crossProduct, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> ring
  refine ⟨hcross, ?_⟩
  rw [hcross, neg_add_cancel, smul_zero]

/-- **Theorem 5(d)(i)–(ii) — Curl components of linear rotational EMF from basis-vector values:**
for any `Ω, B₀ ∈ ℝ³`, the curl components of `E(r) = (Ω × r) × B₀` computed from its values
at the basis vectors equal `Ω × B₀`. -/
theorem theorem5_part_d_i_rotational_emf_curl (Ω B0 : Vec3) :
    WithLp.toLp 2
      ![(sphereRotEMF Ω B0 eyVec) 2 - (sphereRotEMF Ω B0 ezVec) 1,
        (sphereRotEMF Ω B0 ezVec) 0 - (sphereRotEMF Ω B0 exVec) 2,
        (sphereRotEMF Ω B0 exVec) 1 - (sphereRotEMF Ω B0 eyVec) 0] =
      cross3 Ω B0 := by
  ext i
  fin_cases i <;>
    simp [sphereRotEMF, cross3, exVec, eyVec, ezVec, crossProduct,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

/-- **Properties of the internal sphere Thomson dual current `J_t(r) = (σ_K / 2) (Ω × B₀) × r`:**
(1) tangency on every concentric sphere `⟪J_t(r), r⟫ = 0`;
(2) exact divergence-freeness `∂_x J_{t,x} + ∂_y J_{t,y} + ∂_z J_{t,z} = 0`. -/
theorem sphereEddyCurrent_admissible (σ_K : ℝ) (Ω B0 r : Vec3) :
    ⟪sphereEddyCurrent σ_K Ω B0 r, r⟫ = 0 ∧
    (sphereEddyCurrent σ_K Ω B0 exVec) 0 +
      (sphereEddyCurrent σ_K Ω B0 eyVec) 1 +
      (sphereEddyCurrent σ_K Ω B0 ezVec) 2 = 0 := by
  constructor
  · simp [sphereEddyCurrent, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three, cross3, crossProduct]
    ring
  · simp [sphereEddyCurrent, cross3, exVec, eyVec, ezVec, crossProduct]

/-! ### Exact 3D Ball Lebesgue Integration (`∫_{B_R} r_i r_j = δ_{ij} (4π/15) R⁵`) -/

/-- Sign-flipping linear isometry on `Vec3` negating coordinate `i`. -/
private def flipCoordLI (i : Fin 3) : Vec3 ≃ₗᵢ[ℝ] Vec3 :=
  { toLinearEquiv :=
      { toFun := fun r => WithLp.toLp 2 (fun k => if k = i then -r k else r k)
        invFun := fun r => WithLp.toLp 2 (fun k => if k = i then -r k else r k)
        left_inv := fun r => by ext k; dsimp; split_ifs <;> simp
        right_inv := fun r => by ext k; dsimp; split_ifs <;> simp
        map_add' := fun x y => by ext k; dsimp; split_ifs <;> [ring; rfl]
        map_smul' := fun c x => by ext k; dsimp; split_ifs <;> simp }
    norm_map' := fun r => by
      simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      change (if k = i then -r k else r k) ^ 2 = (r k) ^ 2
      split_ifs <;> ring }

/-- Coordinate-swapping linear isometry on `Vec3` swapping coordinates `i` and `j`. -/
private def swapCoordLI (i j : Fin 3) : Vec3 ≃ₗᵢ[ℝ] Vec3 :=
  { toLinearEquiv :=
      { toFun := fun r => WithLp.toLp 2 (fun k => r (Equiv.swap i j k))
        invFun := fun r => WithLp.toLp 2 (fun k => r (Equiv.swap i j k))
        left_inv := fun r => by ext k; simp
        right_inv := fun r => by ext k; simp
        map_add' := fun x y => by ext k; simp
        map_smul' := fun c x => by ext k; simp }
    norm_map' := fun r => by
      simp only [EuclideanSpace.norm_eq]
      congr 1
      exact Equiv.sum_comp (Equiv.swap i j) (fun k => ‖r k‖ ^ 2) }

/-- Odd cross-product coordinate integrals vanish on `Metric.ball (0 : Vec3) R` for `i ≠ j`. -/
lemma integral_ball_coord_mul_eq_zero (R : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    ∫ r in Metric.ball (0 : Vec3) R, r i * r j = 0 := by
  let T := flipCoordLI i
  have hmp : MeasurePreserving T volume volume := T.measurePreserving
  have hpre : T ⁻¹' Metric.ball (0 : Vec3) R = Metric.ball (0 : Vec3) R := by
    ext r; simp only [mem_preimage, Metric.mem_ball, dist_zero_right, T.norm_map]
  have hch := hmp.setIntegral_preimage_emb T.toHomeomorph.measurableEmbedding
    (fun r : Vec3 => r i * r j) (Metric.ball (0 : Vec3) R)
  rw [hpre] at hch
  have hneg : (∫ r in Metric.ball (0 : Vec3) R, (T r) i * (T r) j) =
      -(∫ r in Metric.ball (0 : Vec3) R, r i * r j) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_ball (fun r _ => ?_)
    have h1 : (T r) i = -r i := by simp [T, flipCoordLI]
    have h2 : (T r) j = r j := by simp [T, flipCoordLI, hij.symm]
    rw [h1, h2]; ring
  linarith

/-- All three squared coordinate integrals are equal on `Metric.ball (0 : Vec3) R`. -/
lemma integral_ball_coord_sq_eq (R : ℝ) (i j : Fin 3) :
    (∫ r in Metric.ball (0 : Vec3) R, (r i) ^ 2) =
      ∫ r in Metric.ball (0 : Vec3) R, (r j) ^ 2 := by
  let T := swapCoordLI i j
  have hmp : MeasurePreserving T volume volume := T.measurePreserving
  have hpre : T ⁻¹' Metric.ball (0 : Vec3) R = Metric.ball (0 : Vec3) R := by
    ext r; simp only [mem_preimage, Metric.mem_ball, dist_zero_right, T.norm_map]
  have hch := hmp.setIntegral_preimage_emb T.toHomeomorph.measurableEmbedding
    (fun r : Vec3 => (r i) ^ 2) (Metric.ball (0 : Vec3) R)
  rw [hpre] at hch
  rw [← hch]
  refine setIntegral_congr_fun measurableSet_ball (fun r _ => ?_)
  simp [T, swapCoordLI]

/-- Exact 3D ball integral `∫_{B_R} (r 0)² dV = (4π / 15) R⁵` for `R ≥ 0`, proved via
Fubini slicing `Vec3 ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2)` and the 2D disk area `π (R² - z²)`. -/
lemma integral_ball_coord0_sq {R : ℝ} (hR : 0 ≤ R) :
    (∫ r in Metric.ball (0 : Vec3) R, (r 0) ^ 2) = (4 * Real.pi / 15) * R ^ 5 := by
  -- Compose the measure-preserving measurable equivalences:
  -- `Vec3 ≃ᵐ (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2)`
  let e1 := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let e3 := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  let e : Vec3 ≃ᵐ (ℝ × EuclideanSpace ℝ (Fin 2)) := (e1.trans e2).trans e3
  have hmp1 : MeasurePreserving e1 volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hmp2 : MeasurePreserving e2 volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have hmp3 : MeasurePreserving e3 volume volume :=
    (MeasurePreserving.id volume).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  have hmp : MeasurePreserving e volume volume := (hmp3.comp hmp2).comp hmp1
  let B' : Set (ℝ × EuclideanSpace ℝ (Fin 2)) := {p | p.1 ^ 2 + ‖p.2‖ ^ 2 < R ^ 2}
  have hpre : e ⁻¹' B' = Metric.ball (0 : Vec3) R := by
    ext r
    simp only [mem_preimage, mem_ofPred_eq, Metric.mem_ball, dist_zero_right, B']
    have hnorm : ‖r‖ ^ 2 = (r 0) ^ 2 + ‖(e r).2‖ ^ 2 := by
      have h1 : ‖r‖ ^ 2 = ∑ k : Fin 3, ‖r k‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)]
      have h2 : ‖(e r).2‖ ^ 2 = (r 1) ^ 2 + (r 2) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _),
          Fin.sum_univ_two]
        have hc0 : (e r).2 0 = r 1 := rfl
        have hc1 : (e r).2 1 = r 2 := rfl
        rw [hc0, hc1]
        simp [Real.norm_eq_abs, sq_abs]
      rw [h1, Fin.sum_univ_three, h2]
      simp [Real.norm_eq_abs, sq_abs]; ring
    have he1 : (e r).1 = r 0 := rfl
    rw [he1, ← hnorm]
    constructor
    · intro h
      have hlt : ‖r‖ ^ 2 < R ^ 2 := h
      nlinarith [norm_nonneg r]
    · intro h
      exact sq_lt_sq' (by linarith [norm_nonneg r]) h
  have hch := hmp.setIntegral_preimage_emb e.measurableEmbedding
    (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.1 ^ 2) B'
  rw [hpre] at hch
  have hLHS : (∫ r in Metric.ball (0 : Vec3) R, (r 0) ^ 2) =
      ∫ p in B', p.1 ^ 2 := by
    rw [← hch]
    refine setIntegral_congr_fun measurableSet_ball (fun r _ => ?_)
    rfl
  rw [hLHS]
  -- Evaluate `∫ p in B', p.1 ^ 2` via Tonelli/Fubini using indicator function
  have hB'_meas : MeasurableSet B' :=
    measurableSet_lt (by fun_prop) measurable_const
  rw [← integral_indicator hB'_meas]
  have hint_prod : Integrable (B'.indicator (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.1 ^ 2)) (volume.prod volume) := by
    have hcont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.1 ^ 2)
        (Icc (-R) R ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) := by fun_prop
    have hcomp : IsCompact (Icc (-R) R ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) :=
      isCompact_Icc.prod (isCompact_closedBall 0 R)
    have hsub : B' ⊆ Icc (-R) R ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := by
      intro p hp
      simp only [B', mem_ofPred_eq] at hp
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · nlinarith [sq_nonneg ‖p.2‖]
      · nlinarith [sq_nonneg ‖p.2‖]
      · simp only [Metric.mem_closedBall, dist_zero_right]
        nlinarith [sq_nonneg p.1, norm_nonneg p.2]
    exact (hcont.integrableOn_compact hcomp).mono_set hsub |>.integrable_indicator hB'_meas
  change (∫ p : ℝ × EuclideanSpace ℝ (Fin 2), B'.indicator (fun p => p.1 ^ 2) p ∂(volume.prod volume)) = _
  rw [MeasureTheory.integral_prod _ hint_prod]
  -- For each `z`, the inner integral over `w ∈ ℝ²` is `z² * (if |z| < R then π (R² - z²) else 0)`
  have hinner : ∀ z : ℝ,
      (∫ w : EuclideanSpace ℝ (Fin 2), B'.indicator (fun p => p.1 ^ 2) (z, w)) =
        (Ioo (-R) R).indicator (fun z => z ^ 2 * (Real.pi * (R ^ 2 - z ^ 2))) z := by
    intro z
    by_cases hz : z ∈ Ioo (-R) R
    · rw [indicator_of_mem hz]
      have hrad_pos : 0 < R ^ 2 - z ^ 2 := by nlinarith [hz.1, hz.2]
      set ρ := Real.sqrt (R ^ 2 - z ^ 2)
      have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hrad_pos
      have hslice : ∀ w : EuclideanSpace ℝ (Fin 2),
          B'.indicator (fun p => p.1 ^ 2) (z, w) =
            (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ).indicator (fun _ => z ^ 2) w := by
        intro w
        by_cases hw : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ
        · have hw' : (z, w) ∈ B' := by
            simp only [Metric.mem_ball, dist_zero_right] at hw
            simp only [B', mem_ofPred_eq]
            have hsq : ‖w‖ ^ 2 < ρ ^ 2 := sq_lt_sq' (by linarith [norm_nonneg w]) hw
            rw [Real.sq_sqrt hrad_pos.le] at hsq
            linarith
          rw [indicator_of_mem hw', indicator_of_mem hw]
        · have hw' : (z, w) ∉ B' := by
            simp only [Metric.mem_ball, dist_zero_right, not_lt] at hw
            simp only [B', mem_ofPred_eq, not_lt]
            have hsq : ρ ^ 2 ≤ ‖w‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg w]) hw
            rw [Real.sq_sqrt hrad_pos.le] at hsq
            linarith
          rw [indicator_of_notMem hw', indicator_of_notMem hw]
      simp_rw [hslice]
      rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_comm,
        Measure.real_def, EuclideanSpace.volume_ball]
      simp only [Fintype.card_fin, Nat.cast_ofNat]
      have hG : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
        norm_num [Real.Gamma_two]
      rw [hG, div_one, Real.sq_sqrt Real.pi_pos.le, ← ENNReal.ofReal_pow hρ_pos.le,
        ← ENNReal.ofReal_mul (sq_nonneg ρ), ENNReal.toReal_ofReal (by positivity),
        Real.sq_sqrt hrad_pos.le]
      ring
    · rw [indicator_of_notMem hz]
      have hzero : ∀ w : EuclideanSpace ℝ (Fin 2), B'.indicator (fun p => p.1 ^ 2) (z, w) = 0 := by
        intro w
        apply indicator_of_notMem
        simp only [B', mem_ofPred_eq, not_lt]
        have hsq : R ^ 2 ≤ z ^ 2 := by
          simp only [mem_Ioo, not_and_or, not_lt] at hz
          rcases hz with h | h <;> nlinarith
        nlinarith [sq_nonneg ‖w‖]
      simp [hzero]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Ioo,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  -- Evaluate `∫ z in (-R)..R, z² * (π * (R² - z²)) = (4π / 15) R⁵` by FTC
  let F : ℝ → ℝ := fun z => Real.pi * ((1 / 3 : ℝ) * R ^ 2 * z ^ 3 - (1 / 5 : ℝ) * z ^ 5)
  have hF : ∀ z ∈ uIcc (-R) R, HasDerivAt F (z ^ 2 * (Real.pi * (R ^ 2 - z ^ 2))) z := fun z _ => by
    have ha : HasDerivAt (fun x : ℝ => (1 / 3 : ℝ) * R ^ 2 * x ^ 3)
        ((1 / 3 : ℝ) * R ^ 2 * (3 * z ^ 2)) z := by
      convert (hasDerivAt_pow 3 z).const_mul ((1 / 3 : ℝ) * R ^ 2) using 1
    have hb : HasDerivAt (fun x : ℝ => (1 / 5 : ℝ) * x ^ 5) ((1 / 5 : ℝ) * (5 * z ^ 4)) z := by
      convert (hasDerivAt_pow 5 z).const_mul (1 / 5 : ℝ) using 1
    convert (ha.sub hb).const_mul Real.pi using 1; ring
  have hcont : Continuous fun z : ℝ => z ^ 2 * (Real.pi * (R ^ 2 - z ^ 2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _)]
  simp only [F]; ring

/-- **Exact 3D Euclidean ball integral of any symmetric quadratic form `∑_{i,j} c_{ij} r_i r_j`:**
equals `(c_{00} + c_{11} + c_{22}) * (4π / 15) * R⁵`. -/
lemma integral_ball_quadForm {R : ℝ} (hR : 0 ≤ R) (c : Fin 3 → Fin 3 → ℝ) :
    (∫ r in Metric.ball (0 : Vec3) R, ∑ i : Fin 3, ∑ j : Fin 3, c i j * (r i * r j)) =
      (c 0 0 + c 1 1 + c 2 2) * ((4 * Real.pi / 15) * R ^ 5) := by
  have hint_ij : ∀ i j : Fin 3, IntegrableOn (fun r : Vec3 => c i j * (r i * r j))
      (Metric.ball (0 : Vec3) R) volume := fun i j => by
    have hcont : Continuous (fun r : Vec3 => c i j * (r i * r j)) := by fun_prop
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      Metric.ball_subset_closedBall
  have hsum1 : (∫ r in Metric.ball (0 : Vec3) R, ∑ i : Fin 3, ∑ j : Fin 3, c i j * (r i * r j)) =
      ∑ i : Fin 3, ∑ j : Fin 3, c i j * (∫ r in Metric.ball (0 : Vec3) R, r i * r j) := by
    simp only [Fin.sum_univ_three]
    have hadd0 : IntegrableOn (fun r : Vec3 =>
        c 0 0 * (r 0 * r 0) + c 0 1 * (r 0 * r 1) + c 0 2 * (r 0 * r 2))
        (Metric.ball (0 : Vec3) R) volume :=
      ((hint_ij 0 0).add (hint_ij 0 1)).add (hint_ij 0 2)
    have hadd1 : IntegrableOn (fun r : Vec3 =>
        c 1 0 * (r 1 * r 0) + c 1 1 * (r 1 * r 1) + c 1 2 * (r 1 * r 2))
        (Metric.ball (0 : Vec3) R) volume :=
      ((hint_ij 1 0).add (hint_ij 1 1)).add (hint_ij 1 2)
    have hadd2 : IntegrableOn (fun r : Vec3 =>
        c 2 0 * (r 2 * r 0) + c 2 1 * (r 2 * r 1) + c 2 2 * (r 2 * r 2))
        (Metric.ball (0 : Vec3) R) volume :=
      ((hint_ij 2 0).add (hint_ij 2 1)).add (hint_ij 2 2)
    have hadd01 : IntegrableOn (fun r : Vec3 =>
        (c 0 0 * (r 0 * r 0) + c 0 1 * (r 0 * r 1) + c 0 2 * (r 0 * r 2)) +
        (c 1 0 * (r 1 * r 0) + c 1 1 * (r 1 * r 1) + c 1 2 * (r 1 * r 2)))
        (Metric.ball (0 : Vec3) R) volume := hadd0.add hadd1
    rw [integral_add hadd01 hadd2, integral_add hadd0 hadd1]
    have hrow : ∀ i : Fin 3,
        (∫ r in Metric.ball (0 : Vec3) R,
          c i 0 * (r i * r 0) + c i 1 * (r i * r 1) + c i 2 * (r i * r 2)) =
        c i 0 * (∫ r in Metric.ball (0 : Vec3) R, r i * r 0) +
        c i 1 * (∫ r in Metric.ball (0 : Vec3) R, r i * r 1) +
        c i 2 * (∫ r in Metric.ball (0 : Vec3) R, r i * r 2) := fun i => by
      have hi01 : IntegrableOn (fun r : Vec3 => c i 0 * (r i * r 0) + c i 1 * (r i * r 1))
          (Metric.ball (0 : Vec3) R) volume := (hint_ij i 0).add (hint_ij i 1)
      rw [integral_add hi01 (hint_ij i 2), integral_add (hint_ij i 0) (hint_ij i 1),
        integral_const_mul, integral_const_mul, integral_const_mul]
    rw [hrow 0, hrow 1, hrow 2]
  rw [hsum1, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three]
  have h01 := integral_ball_coord_mul_eq_zero R (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := integral_ball_coord_mul_eq_zero R (show (0 : Fin 3) ≠ 2 by decide)
  have h10 := integral_ball_coord_mul_eq_zero R (show (1 : Fin 3) ≠ 0 by decide)
  have h12 := integral_ball_coord_mul_eq_zero R (show (1 : Fin 3) ≠ 2 by decide)
  have h20 := integral_ball_coord_mul_eq_zero R (show (2 : Fin 3) ≠ 0 by decide)
  have h21 := integral_ball_coord_mul_eq_zero R (show (2 : Fin 3) ≠ 1 by decide)
  have h00 : (∫ r in Metric.ball (0 : Vec3) R, r 0 * r 0) = (4 * Real.pi / 15) * R ^ 5 := by
    simpa [sq] using integral_ball_coord0_sq hR
  have h11 : (∫ r in Metric.ball (0 : Vec3) R, r 1 * r 1) = (4 * Real.pi / 15) * R ^ 5 := by
    simpa [sq] using (integral_ball_coord_sq_eq R 1 0).trans (integral_ball_coord0_sq hR)
  have h22 : (∫ r in Metric.ball (0 : Vec3) R, r 2 * r 2) = (4 * Real.pi / 15) * R ^ 5 := by
    simpa [sq] using (integral_ball_coord_sq_eq R 2 0).trans (integral_ball_coord0_sq hR)
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  ring

/-- **Exact 3D ball evaluation of the Thomson dual functional on `sphereEddyCurrent` (Step 5.4 item 2):**
`2 ∫_{B_R} ⟪J_t(r), (Ω × r) × B₀⟫ dV - (1/σ_K) ∫_{B_R} ‖J_t(r)‖² dV = (2π/15) σ_K R⁵ ‖Ω × B₀‖²`. -/
theorem sphereEddyCurrent_exact_thomson_integral {σ_K R : ℝ} (hσK : 0 < σ_K) (hR : 0 ≤ R)
    (Ω B0 : Vec3) :
    2 * (∫ r in Metric.ball (0 : Vec3) R, ⟪sphereEddyCurrent σ_K Ω B0 r, sphereRotEMF Ω B0 r⟫) -
      (1 / σ_K) * (∫ r in Metric.ball (0 : Vec3) R, ‖sphereEddyCurrent σ_K Ω B0 r‖ ^ 2) =
      (2 * Real.pi / 15) * σ_K * R ^ 5 * ‖cross3 Ω B0‖ ^ 2 := by
  let v := cross3 Ω B0
  let basis : Fin 3 → Vec3 := ![exVec, eyVec, ezVec]
  -- Express both integrands explicitly as quadratic forms `∑_{i,j} c_{ij} r_i r_j`
  let c1 : Fin 3 → Fin 3 → ℝ := fun i j =>
    ⟪sphereEddyCurrent σ_K Ω B0 (basis i), sphereRotEMF Ω B0 (basis j)⟫
  let c2 : Fin 3 → Fin 3 → ℝ := fun i j =>
    ⟪sphereEddyCurrent σ_K Ω B0 (basis i), sphereEddyCurrent σ_K Ω B0 (basis j)⟫
  have hlin1 : ∀ r : Vec3,
      ⟪sphereEddyCurrent σ_K Ω B0 r, sphereRotEMF Ω B0 r⟫ =
        ∑ i : Fin 3, ∑ j : Fin 3, c1 i j * (r i * r j) := by
    intro r
    simp [Fin.sum_univ_three, c1, basis, exVec, eyVec, ezVec, sphereEddyCurrent, sphereRotEMF,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, cross3, crossProduct]
    ring
  have hlin2 : ∀ r : Vec3,
      ‖sphereEddyCurrent σ_K Ω B0 r‖ ^ 2 =
        ∑ i : Fin 3, ∑ j : Fin 3, c2 i j * (r i * r j) := by
    intro r
    have hns : ‖sphereEddyCurrent σ_K Ω B0 r‖ ^ 2 =
        ((sphereEddyCurrent σ_K Ω B0 r) 0) ^ 2 +
        ((sphereEddyCurrent σ_K Ω B0 r) 1) ^ 2 +
        ((sphereEddyCurrent σ_K Ω B0 r) 2) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _),
        Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hns]
    simp [Fin.sum_univ_three, c2, basis, exVec, eyVec, ezVec, sphereEddyCurrent,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, cross3, crossProduct]
    ring
  have hI1 : (∫ r in Metric.ball (0 : Vec3) R, ⟪sphereEddyCurrent σ_K Ω B0 r, sphereRotEMF Ω B0 r⟫) =
      (c1 0 0 + c1 1 1 + c1 2 2) * ((4 * Real.pi / 15) * R ^ 5) := by
    rw [setIntegral_congr_fun measurableSet_ball (fun r _ => hlin1 r)]
    exact integral_ball_quadForm hR c1
  have hI2 : (∫ r in Metric.ball (0 : Vec3) R, ‖sphereEddyCurrent σ_K Ω B0 r‖ ^ 2) =
      (c2 0 0 + c2 1 1 + c2 2 2) * ((4 * Real.pi / 15) * R ^ 5) := by
    rw [setIntegral_congr_fun measurableSet_ball (fun r _ => hlin2 r)]
    exact integral_ball_quadForm hR c2
  have hv_sq : ‖cross3 Ω B0‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
    dsimp [v]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _),
      Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  have htr1 : c1 0 0 + c1 1 1 + c1 2 2 = (σ_K / 2) * ‖cross3 Ω B0‖ ^ 2 := by
    rw [hv_sq]
    simp [c1, basis, exVec, eyVec, ezVec, v, sphereEddyCurrent, sphereRotEMF,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      cross3, crossProduct]
    ring
  have htr2 : c2 0 0 + c2 1 1 + c2 2 2 = (σ_K ^ 2 / 2) * ‖cross3 Ω B0‖ ^ 2 := by
    rw [hv_sq]
    simp [c2, basis, exVec, eyVec, ezVec, v, sphereEddyCurrent,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      cross3, crossProduct]
    ring
  rw [hI1, hI2, htr1, htr2]
  have hσne : σ_K ≠ 0 := hσK.ne'
  field_simp; ring

/-- **Theorem 5(d)(ii) — Conditional conducting-sphere rotational eddy-current torque floor (`eq:t5_rot`):**
for `σ_K, R, ω > 0`, given `hCross` and the coupled Thomson inequality `hThomson`, proves via
literal 3D Lebesgue integration over `Metric.ball (0 : Vec3) R` that
`(2π / 15) σ_K ω B₀² R⁵ sin²α = (1/10) σ_K ω B₀² V_K R² sin²α ≤ τ_D`
(vacuum-limit attainment and exact creeping torque are not formalized). -/
theorem theorem5_part_d_ii_conducting_sphere_torque
    {σ_K R ω B0 α τ_D : ℝ} (Ω B0_vec : Vec3)
    (hσK : 0 < σ_K) (hR : 0 < R) (hω : 0 < ω)
    (hCross : ‖cross3 Ω B0_vec‖ ^ 2 = ω ^ 2 * B0 ^ 2 * (Real.sin α) ^ 2)
    (hThomson :
      2 * (∫ r in Metric.ball (0 : Vec3) R, ⟪sphereEddyCurrent σ_K Ω B0_vec r, sphereRotEMF Ω B0_vec r⟫) -
        (1 / σ_K) * (∫ r in Metric.ball (0 : Vec3) R, ‖sphereEddyCurrent σ_K Ω B0_vec r‖ ^ 2) ≤
        τ_D * ω) :
    sphereTorqueFloor σ_K ω B0 R α ≤ τ_D ∧
    sphereTorqueFloor σ_K ω B0 R α =
      (1 / 10 : ℝ) * σ_K * ω * B0 ^ 2 * sphereVol R * R ^ 2 * (Real.sin α) ^ 2 := by
  have hexact := sphereEddyCurrent_exact_thomson_integral hσK hR.le Ω B0_vec
  rw [hexact, hCross] at hThomson
  constructor
  · have hmul : sphereTorqueFloor σ_K ω B0 R α * ω ≤ τ_D * ω := by
      simp only [sphereTorqueFloor]
      linarith
    exact le_of_mul_le_mul_right hmul hω
  · simp only [sphereTorqueFloor, sphereVol]; ring

/-- Conditional `σ_K → ∞` linear lower bound and divergence of braking power and torque given
the uniform linear power floor `hFloor` at fixed `R > 0`, `ω > 0`, and `Ω × B₀ ≠ 0` (Theorem 5(d)(ii)). -/
theorem theorem5_part_d_ii_divergence {R ω : ℝ} {Ω B0_vec : Vec3}
    (hR : 0 < R) (hω : 0 < ω) (hCross : cross3 Ω B0_vec ≠ 0)
    (τ_D : ℝ → ℝ)
    (hFloor : ∀ σ_K > 0, (2 * Real.pi / 15) * σ_K * R ^ 5 * ‖cross3 Ω B0_vec‖ ^ 2 ≤ τ_D σ_K * ω) :
    (∀ σ_K > 0, ((2 * Real.pi / 15) * R ^ 5 * ‖cross3 Ω B0_vec‖ ^ 2 / ω) * σ_K ≤ τ_D σ_K) ∧
    Tendsto (fun σ_K => τ_D σ_K * ω) atTop atTop ∧ Tendsto τ_D atTop atTop := by
  set c := (2 * Real.pi / 15) * R ^ 5 * ‖cross3 Ω B0_vec‖ ^ 2
  have hc_pos : 0 < c := by
    have hnorm : 0 < ‖cross3 Ω B0_vec‖ := norm_pos_iff.mpr hCross
    dsimp [c]; positivity
  have hlin : ∀ σ_K > 0, (c / ω) * σ_K ≤ τ_D σ_K := by
    intro σ_K hσK
    have h := hFloor σ_K hσK
    have hmul : ((c / ω) * σ_K) * ω ≤ τ_D σ_K * ω := by
      have hL : ((c / ω) * σ_K) * ω = (2 * Real.pi / 15) * σ_K * R ^ 5 * ‖cross3 Ω B0_vec‖ ^ 2 := by
        dsimp [c]; field_simp [hω.ne']
      linarith
    exact le_of_mul_le_mul_right hmul hω
  have h1 : Tendsto (fun σ_K => τ_D σ_K * ω) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop hc_pos)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ_K hσK
    have := hFloor σ_K hσK
    dsimp [c] at *; linarith
  refine ⟨hlin, h1, ?_⟩
  have h2 : τ_D = (fun σ_K => (τ_D σ_K * ω) * ω⁻¹) := by
    ext σ_K; field_simp [hω.ne']
  rw [h2]
  exact h1.atTop_mul_const (inv_pos.mpr hω)

/-! ## Direct Lemma 2.1 Derivation for 5(a), Rotational Conductivity Monotonicity/Concavity, and Thomson-Linked 5(d)(ii) Divergence -/

/-- **Theorem 5(a) passive-form monotonicity and concavity directly from Lemma 2.1 (`PrimalDualSystem`):**
for any family `S : C → PrimalDualSystem H L` sharing `G`, nonempty admissible velocity class `X`
with nonnegative viscous dissipation `D_visc` and EMF `E_star`, `F_Stokes(c) := U⁻¹ inf_u (D_visc u + (S c).J_tot (E_star u))`
is monotone nondecreasing and concave in `W_wall` at fixed `G` (without assuming `D_tot` is affine;
that body conductivity `Σ_K` enters only through such a passive form is not formalized). -/
theorem theorem5_part_a_translation_from_primalDual {H L X C : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    [Nonempty X] {U : ℝ} (hU : 0 < U)
    (G : H →L[ℝ] L) (S : C → PrimalDualSystem H L) (hG : ∀ c, (S c).G = G)
    (D_visc : X → ℝ) (hDv : ∀ u, 0 ≤ D_visc u) (E_star : X → L) :
    let F_Stokes := fun c => sInf (Set.range fun u : X => D_visc u + (S c).J_tot (E_star u)) / U
    (∀ c₁ c₂ : C, (∀ η : H, (S c₁).W_wall η ≤ (S c₂).W_wall η) → F_Stokes c₁ ≤ F_Stokes c₂) ∧
    (∀ (c₁ c₂ c_mix : C) (lam : ℝ), lam ∈ Icc (0 : ℝ) 1 →
      (∀ η : H, (1 - lam) * (S c₁).W_wall η + lam * (S c₂).W_wall η ≤ (S c_mix).W_wall η) →
      (1 - lam) * F_Stokes c₁ + lam * F_Stokes c₂ ≤ F_Stokes c_mix) := by
  intro F_Stokes
  obtain ⟨hMono, hConc, _⟩ := primalDual_total_infimum_mono_and_concave G S hG D_visc hDv E_star
  refine ⟨fun c₁ c₂ hle => div_le_div_of_nonneg_right (hMono c₁ c₂ hle) hU.le, ?_⟩
  intro c₁ c₂ c_mix lam hlam hwall
  dsimp [F_Stokes]
  have h1 := div_le_div_of_nonneg_right (hConc c₁ c₂ c_mix lam hlam hwall) hU.le
  have hlhs : ((1 - lam) * sInf (Set.range fun u : X => D_visc u + (S c₁).J_tot (E_star u)) +
      lam * sInf (Set.range fun u : X => D_visc u + (S c₂).J_tot (E_star u))) / U =
      (1 - lam) * (sInf (Set.range fun u : X => D_visc u + (S c₁).J_tot (E_star u)) / U) +
      lam * (sInf (Set.range fun u : X => D_visc u + (S c₂).J_tot (E_star u)) / U) := by ring
  linarith

/-- **Theorem 5(a) rotational orbit-average conductivity monotonicity and concavity:**
if for each instant `t > 0`, the fixed-orientation Stokes torque `τ_Stokes_t t c` is monotone
nondecreasing and concave in conductivity data `c`, then its orbit average `τ_orbit c` along
any positive sequence `T_k > 0` inherits monotonicity and concavity in `c`. -/
theorem theorem5_part_a_rotation_conductivity {C : Type*}
    (T : ℕ → ℝ) (hT : ∀ k, 0 < T k)
    (τ_Stokes_t : ℝ → C → ℝ) (τ_orbit : C → ℝ)
    (hτ_int : ∀ c k, IntegrableOn (fun t => τ_Stokes_t t c) (Ioc 0 (T k)) volume)
    (hτ_avg : ∀ c, Tendsto (fun k => (∫ t in Ioc 0 (T k), τ_Stokes_t t c) / T k) atTop (nhds (τ_orbit c))) :
    (∀ c₁ c₂ : C, (∀ t > 0, τ_Stokes_t t c₁ ≤ τ_Stokes_t t c₂) → τ_orbit c₁ ≤ τ_orbit c₂) ∧
    (∀ (c₁ c₂ c_mix : C) (lam : ℝ), lam ∈ Icc (0 : ℝ) 1 →
      (∀ t > 0, (1 - lam) * τ_Stokes_t t c₁ + lam * τ_Stokes_t t c₂ ≤ τ_Stokes_t t c_mix) →
      (1 - lam) * τ_orbit c₁ + lam * τ_orbit c₂ ≤ τ_orbit c_mix) := by
  constructor
  · intro c₁ c₂ hle
    refine le_of_tendsto_of_tendsto (hτ_avg c₁) (hτ_avg c₂) (Eventually.of_forall fun k => ?_)
    have hint := setIntegral_mono_on (hτ_int c₁ k) (hτ_int c₂ k) measurableSet_Ioc (fun t ht => hle t ht.1)
    exact div_le_div_of_nonneg_right hint (hT k).le
  · intro c₁ c₂ c_mix lam hlam hconc
    have hcomb_lim : Tendsto (fun k =>
        (1 - lam) * ((∫ t in Ioc 0 (T k), τ_Stokes_t t c₁) / T k) +
        lam * ((∫ t in Ioc 0 (T k), τ_Stokes_t t c₂) / T k))
        atTop (nhds ((1 - lam) * τ_orbit c₁ + lam * τ_orbit c₂)) :=
      ((hτ_avg c₁).const_mul (1 - lam)).add ((hτ_avg c₂).const_mul lam)
    refine le_of_tendsto_of_tendsto hcomb_lim (hτ_avg c_mix) (Eventually.of_forall fun k => ?_)
    have hInt_comb : IntegrableOn (fun t => (1 - lam) * τ_Stokes_t t c₁ + lam * τ_Stokes_t t c₂)
        (Ioc 0 (T k)) volume :=
      ((hτ_int c₁ k).const_mul (1 - lam)).add ((hτ_int c₂ k).const_mul lam)
    have hint := setIntegral_mono_on hInt_comb (hτ_int c_mix k) measurableSet_Ioc
      (fun t ht => hconc t ht.1)
    rw [integral_add ((hτ_int c₁ k).const_mul _) ((hτ_int c₂ k).const_mul _),
      integral_const_mul, integral_const_mul] at hint
    have hdiv := div_le_div_of_nonneg_right hint (hT k).le
    have hL : (1 - lam) * ((∫ t in Ioc 0 (T k), τ_Stokes_t t c₁) / T k) +
        lam * ((∫ t in Ioc 0 (T k), τ_Stokes_t t c₂) / T k) =
        ((1 - lam) * (∫ t in Ioc 0 (T k), τ_Stokes_t t c₁) +
          lam * (∫ t in Ioc 0 (T k), τ_Stokes_t t c₂)) / T k := by ring
    linarith

/-- **Theorem 5(d)(ii) `σ_K → ∞` linear torque lower bound and divergence directly from the
3D ball Thomson dual integral (`hThomson`)** — eliminating the separate `hFloor` hypothesis by
invoking `sphereEddyCurrent_exact_thomson_integral` directly. -/
theorem theorem5_part_d_ii_divergence_of_thomson {R ω : ℝ} {Ω B0_vec : Vec3}
    (hR : 0 < R) (hω : 0 < ω) (hCross : cross3 Ω B0_vec ≠ 0)
    (τ_D : ℝ → ℝ)
    (hThomson : ∀ σ_K > 0,
      2 * (∫ r in Metric.ball (0 : Vec3) R, ⟪sphereEddyCurrent σ_K Ω B0_vec r, sphereRotEMF Ω B0_vec r⟫) -
        (1 / σ_K) * (∫ r in Metric.ball (0 : Vec3) R, ‖sphereEddyCurrent σ_K Ω B0_vec r‖ ^ 2) ≤
        τ_D σ_K * ω) :
    (∀ σ_K > 0, ((2 * Real.pi / 15) * R ^ 5 * ‖cross3 Ω B0_vec‖ ^ 2 / ω) * σ_K ≤ τ_D σ_K) ∧
    Tendsto (fun σ_K => τ_D σ_K * ω) atTop atTop ∧ Tendsto τ_D atTop atTop := by
  apply theorem5_part_d_ii_divergence hR hω hCross τ_D
  intro σ_K hσK
  have hexact := sphereEddyCurrent_exact_thomson_integral hσK hR.le Ω B0_vec
  have ht := hThomson σ_K hσK
  linarith

end LiquidMetalMHD

