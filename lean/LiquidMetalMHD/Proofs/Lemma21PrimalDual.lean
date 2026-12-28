-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LiquidMetalMHD.Defs

/-!
# LiquidMetalMHD.Proofs.Lemma21PrimalDual — Abstract Coercive Hilbert Primal–Dual Engine

Proves the abstract coercive Hilbert-space formulation of Lemma 2.1 (`lemma_2_1_primal_dual`,
`lemma_2_1_J_tot_convex`) for any `PrimalDualSystem H L` via Mathlib's Lax–Milgram theorem
(`IsCoercive.continuousLinearEquivOfBilin`), plus the separate order-theoretic lemma
`infimum_mono_and_concave` used for Theorems 2 and 5:
1. Existence and uniqueness of the primal minimizer `η_min ∈ H` and its Euler–Lagrange
   characterization.
2. Hilbert Thomson dual equality attained at `J_min = E_* - G η_min` and wall Legendre
   conjugate identity.
3. Wall-free multiplicative Cauchy–Schwarz floor.
4. Convexity of `E_* ↦ J_tot(E_*)` on `L`.
5. Separate order-theoretic monotonicity and concavity of pointwise infima of monotone affine
   families (`infimum_mono_and_concave`).

PDE Sobolev-quotient realization, exterior `L² ∩ L^{6/5}` admissibility, paired wall-current
bounds, and weak lower semicontinuity of total dissipation are not formalized in Lean.
-/

@[expose] public section

noncomputable section

namespace LiquidMetalMHD

open scoped RealInnerProductSpace

section PrimalDual

variable {H L : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]

/-- Continuous symmetric bilinear form `a_E(x, y) = ⟪G x, G y⟫ + B_wall x y` on `H_ℰ`. -/
def PrimalDualSystem.bilinForm (S : PrimalDualSystem H L) : H →L[ℝ] H →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun x =>
        { toFun := fun y => ⟪S.G x, S.G y⟫ + S.B_wall x y
          map_add' := fun y₁ y₂ => by
            rw [map_add, inner_add_right, map_add]; ring
          map_smul' := fun r y => by
            rw [map_smul, inner_smul_right, map_smul, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun x₁ x₂ => by
        ext y
        change ⟪S.G (x₁ + x₂), S.G y⟫ + S.B_wall (x₁ + x₂) y =
          (⟪S.G x₁, S.G y⟫ + S.B_wall x₁ y) + (⟪S.G x₂, S.G y⟫ + S.B_wall x₂ y)
        rw [map_add, inner_add_left, map_add]
        change ⟪S.G x₁, S.G y⟫ + ⟪S.G x₂, S.G y⟫ + (S.B_wall x₁ y + S.B_wall x₂ y) = _
        ring
      map_smul' := fun r x => by
        ext y
        change ⟪S.G (r • x), S.G y⟫ + S.B_wall (r • x) y =
          r * (⟪S.G x, S.G y⟫ + S.B_wall x y)
        rw [map_smul, inner_smul_left, map_smul]
        change r * ⟪S.G x, S.G y⟫ + r * S.B_wall x y = _
        ring }
    (‖S.G‖ * ‖S.G‖ + ‖S.B_wall‖)
    (fun x y => by
      change ‖⟪S.G x, S.G y⟫ + S.B_wall x y‖ ≤ (‖S.G‖ * ‖S.G‖ + ‖S.B_wall‖) * ‖x‖ * ‖y‖
      calc ‖⟪S.G x, S.G y⟫ + S.B_wall x y‖
          ≤ ‖⟪S.G x, S.G y⟫‖ + ‖S.B_wall x y‖ := norm_add_le _ _
        _ ≤ ‖S.G x‖ * ‖S.G y‖ + ‖S.B_wall x‖ * ‖y‖ :=
            add_le_add (norm_inner_le_norm _ _) (ContinuousLinearMap.le_opNorm _ _)
        _ ≤ (‖S.G‖ * ‖x‖) * (‖S.G‖ * ‖y‖) + (‖S.B_wall‖ * ‖x‖) * ‖y‖ := by
            gcongr
            · exact S.G.le_opNorm x
            · exact S.G.le_opNorm y
            · exact S.B_wall.le_opNorm x
        _ = (‖S.G‖ * ‖S.G‖ + ‖S.B_wall‖) * ‖x‖ * ‖y‖ := by ring)

lemma PrimalDualSystem.bilinForm_apply (S : PrimalDualSystem H L) (x y : H) :
    S.bilinForm x y = ⟪S.G x, S.G y⟫ + S.B_wall x y := rfl

lemma PrimalDualSystem.bilinForm_symm (S : PrimalDualSystem H L) (x y : H) :
    S.bilinForm x y = S.bilinForm y x := by
  rw [S.bilinForm_apply, S.bilinForm_apply, real_inner_comm, S.hB_symm]

lemma PrimalDualSystem.bilinForm_diag (S : PrimalDualSystem H L) (x : H) :
    S.bilinForm x x = ‖S.G x‖ ^ 2 + S.W_wall x := by
  rw [S.bilinForm_apply, real_inner_self_eq_norm_sq, PrimalDualSystem.W_wall]

lemma PrimalDualSystem.bilinForm_isCoercive (S : PrimalDualSystem H L) :
    IsCoercive S.bilinForm := by
  refine ⟨S.c_coerc, S.hc_pos, fun x => ?_⟩
  rw [S.bilinForm_diag]
  simpa [sq, mul_assoc, PrimalDualSystem.W_wall] using S.hcoerc x

lemma PrimalDualSystem.B_wall_add_left (S : PrimalDualSystem H L) (x y z : H) :
    S.B_wall (x + y) z = S.B_wall x z + S.B_wall y z := by
  rw [map_add]; rfl

lemma PrimalDualSystem.B_wall_sub_left (S : PrimalDualSystem H L) (x y z : H) :
    S.B_wall (x - y) z = S.B_wall x z - S.B_wall y z := by
  rw [map_sub]; rfl

lemma PrimalDualSystem.B_wall_smul_left (S : PrimalDualSystem H L) (r : ℝ) (x z : H) :
    S.B_wall (r • x) z = r * S.B_wall x z := by
  rw [map_smul]; rfl

/-- Quadratic expansion of the primal objective around any point `η`. -/
lemma PrimalDualSystem.primalObj_add (S : PrimalDualSystem H L) (E_star : L) (η δ : H) :
    S.primalObj E_star (η + δ) =
      S.primalObj E_star η - 2 * (⟪E_star - S.G η, S.G δ⟫ - S.B_wall η δ) +
        (‖S.G δ‖ ^ 2 + S.W_wall δ) := by
  simp only [PrimalDualSystem.primalObj, PrimalDualSystem.W_wall]
  have hG : S.G (η + δ) = S.G η + S.G δ := map_add S.G η δ
  rw [hG]
  have h1 : E_star - (S.G η + S.G δ) = (E_star - S.G η) - S.G δ := by abel
  rw [h1, norm_sub_sq_real]
  have hB1 : S.B_wall (η + δ) (η + δ) =
      S.B_wall η η + S.B_wall η δ + S.B_wall δ η + S.B_wall δ δ := by
    rw [S.B_wall_add_left, map_add, map_add]; ring
  rw [hB1, S.hB_symm δ η]
  ring

/-- Existence and uniqueness of the primal minimizer `η_min` satisfying Euler–Lagrange (`eq:lem_el`). -/
theorem PrimalDualSystem.exists_unique_minimizer (S : PrimalDualSystem H L) (E_star : L) :
    ∃! η_min : H,
      (∀ η : H, S.primalObj E_star η_min ≤ S.primalObj E_star η) ∧
      (∀ δη : H, ⟪E_star - S.G η_min, S.G δη⟫ = S.B_wall η_min δη) := by
  let e := S.bilinForm_isCoercive.continuousLinearEquivOfBilin
  let ℓ : StrongDual ℝ H := (innerSL ℝ E_star).comp S.G
  let vℓ : H := (InnerProductSpace.toDual ℝ H).symm ℓ
  let η₀ : H := e.symm vℓ
  have hEL : ∀ δη : H, ⟪E_star - S.G η₀, S.G δη⟫ = S.B_wall η₀ δη := by
    intro δη
    have hEq : S.bilinForm η₀ δη = ℓ δη := by
      have h1 : ⟪e η₀, δη⟫ = S.bilinForm η₀ δη :=
        S.bilinForm_isCoercive.continuousLinearEquivOfBilin_apply η₀ δη
      have h2 : e η₀ = vℓ := e.apply_symm_apply vℓ
      rw [h2] at h1
      have h3 : ⟪vℓ, δη⟫ = ℓ δη := by simp [vℓ]
      linarith
    rw [S.bilinForm_apply] at hEq
    have hℓ : ℓ δη = ⟪E_star, S.G δη⟫ := rfl
    rw [hℓ] at hEq
    rw [inner_sub_left]
    linarith
  have hMin : ∀ η : H, S.primalObj E_star η₀ ≤ S.primalObj E_star η := by
    intro η
    have hδ : η = η₀ + (η - η₀) := by abel
    rw [hδ, S.primalObj_add, hEL (η - η₀), sub_self, mul_zero, sub_zero]
    have hnn : 0 ≤ ‖S.G (η - η₀)‖ ^ 2 + S.W_wall (η - η₀) :=
      add_nonneg (sq_nonneg _) (S.hB_nonneg _)
    linarith
  refine ⟨η₀, ⟨hMin, hEL⟩, ?_⟩
  rintro η ⟨hMin', _⟩
  have hle : S.primalObj E_star η ≤ S.primalObj E_star η₀ := hMin' η₀
  have hδ : η = η₀ + (η - η₀) := by abel
  rw [hδ, S.primalObj_add, hEL (η - η₀), sub_self, mul_zero, sub_zero] at hle
  have hq0 : ‖S.G (η - η₀)‖ ^ 2 + S.W_wall (η - η₀) ≤ 0 := by linarith
  have hco := S.hcoerc (η - η₀)
  have hnorm0 : ‖η - η₀‖ ^ 2 ≤ 0 := by
    have : S.c_coerc * ‖η - η₀‖ ^ 2 ≤ 0 := le_trans hco hq0
    nlinarith [S.hc_pos, sq_nonneg ‖η - η₀‖]
  have hnorm_eq : ‖η - η₀‖ = 0 := by nlinarith [norm_nonneg (η - η₀)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_eq)

/-- Completing-the-square identity underlying the Hilbert Thomson dual (`eq:lem_dual`). -/
lemma PrimalDualSystem.dual_square_identity (S : PrimalDualSystem H L) (E_star J_t : L) (η_min : H) :
    2 * ⟪J_t, E_star⟫ - ‖J_t‖ ^ 2 =
      ‖E_star - S.G η_min‖ ^ 2 - ‖(E_star - S.G η_min) - J_t‖ ^ 2 +
        2 * ⟪J_t, S.G η_min⟫ := by
  have h1 : ‖(E_star - S.G η_min) - J_t‖ ^ 2 =
      ‖E_star - S.G η_min‖ ^ 2 - 2 * ⟪E_star - S.G η_min, J_t⟫ + ‖J_t‖ ^ 2 :=
    norm_sub_sq_real _ _
  rw [h1, inner_sub_left, real_inner_comm E_star J_t, real_inner_comm (S.G η_min) J_t]
  ring

/-- For the minimizing current `J_min = E_* - G η_min`, the wall Legendre conjugate equals
`𝒲_wall(η_min)` exactly. -/
lemma PrimalDualSystem.W_wall_conj_of_EL (S : PrimalDualSystem H L) (E_star : L) (η_min : H)
    (hEL : ∀ δη : H, ⟪E_star - S.G η_min, S.G δη⟫ = S.B_wall η_min δη) :
    S.IsAdmissibleCurrent (E_star - S.G η_min) ∧
    S.W_wall_conj (E_star - S.G η_min) = S.W_wall η_min := by
  have hbound : ∀ η : H, 2 * ⟪E_star - S.G η_min, S.G η⟫ - S.W_wall η ≤ S.W_wall η_min := by
    intro η
    rw [hEL η]
    have hnn : 0 ≤ S.B_wall (η - η_min) (η - η_min) := S.hB_nonneg (η - η_min)
    have hexp : S.B_wall (η - η_min) (η - η_min) =
        S.W_wall η - 2 * S.B_wall η_min η + S.W_wall η_min := by
      simp only [PrimalDualSystem.W_wall]
      rw [S.B_wall_sub_left, map_sub, map_sub, S.hB_symm η η_min]; ring
    linarith
  have hbdd : S.IsAdmissibleCurrent (E_star - S.G η_min) := ⟨S.W_wall η_min, by
    rintro _ ⟨η, rfl⟩; exact hbound η⟩
  refine ⟨hbdd, le_antisymm ?_ ?_⟩
  · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨η, rfl⟩; exact hbound η)
  · have hle : 2 * ⟪E_star - S.G η_min, S.G η_min⟫ - S.W_wall η_min ≤
        S.W_wall_conj (E_star - S.G η_min) :=
      le_csSup hbdd ⟨η_min, rfl⟩
    rw [hEL η_min] at hle
    simp only [PrimalDualSystem.W_wall] at hle ⊢
    linarith

/-- For any wall-free test current `J_t` (`⟪J_t, G η⟫ = 0` for all `η`), `𝒲_wall*(J_t) = 0`. -/
lemma PrimalDualSystem.W_wall_conj_of_wallFree (S : PrimalDualSystem H L) (J_t : L)
    (hFree : S.IsWallFreeCurrent J_t) :
    S.IsAdmissibleCurrent J_t ∧ S.W_wall_conj J_t = 0 := by
  have hbound : ∀ η : H, 2 * ⟪J_t, S.G η⟫ - S.W_wall η ≤ 0 := by
    intro η
    rw [hFree η, mul_zero, zero_sub]
    exact neg_nonpos.mpr (S.hB_nonneg η)
  have hbdd : S.IsAdmissibleCurrent J_t := ⟨0, by rintro _ ⟨η, rfl⟩; exact hbound η⟩
  refine ⟨hbdd, le_antisymm ?_ ?_⟩
  · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨η, rfl⟩; exact hbound η)
  · have hle : 2 * ⟪J_t, S.G 0⟫ - S.W_wall 0 ≤ S.W_wall_conj J_t :=
      le_csSup hbdd ⟨0, rfl⟩
    have h0 : 2 * ⟪J_t, S.G 0⟫ - S.W_wall 0 = 0 := by
      simp [PrimalDualSystem.W_wall]
    linarith

/-- **Abstract coercive Hilbert primal–dual characterization (`Lemma 2.1`):**
Lax–Milgram primal minimization, Thomson dual equality, Legendre wall conjugate, and
wall-free Cauchy–Schwarz floor for any `PrimalDualSystem H L`. -/
theorem lemma_2_1_primal_dual (S : PrimalDualSystem H L) (E_star : L) :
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
        S.W_wall_conj J_t = 0 ∧ ⟪J_t, E_star⟫ ^ 2 ≤ S.J_tot E_star * ‖J_t‖ ^ 2) := by
  obtain ⟨η_min, ⟨hMin, hEL⟩, hUniq⟩ := S.exists_unique_minimizer E_star
  have hJ_eq : S.J_tot E_star = S.primalObj E_star η_min := by
    apply le_antisymm
    · exact csInf_le ⟨S.primalObj E_star η_min, by rintro _ ⟨η, rfl⟩; exact hMin η⟩ ⟨η_min, rfl⟩
    · exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨η, rfl⟩; exact hMin η)
  obtain ⟨hAdm_min, hConj_min⟩ := S.W_wall_conj_of_EL E_star η_min hEL
  have hWeakDual : ∀ J_t : L, S.IsAdmissibleCurrent J_t → S.dualObj E_star J_t ≤ S.J_tot E_star := by
    intro J_t hAdm
    rw [hJ_eq]
    have hmem : 2 * ⟪J_t, S.G η_min⟫ - S.W_wall η_min ≤ S.W_wall_conj J_t :=
      le_csSup hAdm ⟨η_min, rfl⟩
    have hsq := S.dual_square_identity E_star J_t η_min
    simp only [PrimalDualSystem.dualObj, PrimalDualSystem.primalObj]
    linarith [sq_nonneg ‖(E_star - S.G η_min) - J_t‖]
  have hStrongDual : S.dualObj E_star (E_star - S.G η_min) = S.J_tot E_star := by
    rw [hJ_eq]
    have hsq := S.dual_square_identity E_star (E_star - S.G η_min) η_min
    rw [sub_self, norm_zero, zero_pow two_ne_zero, sub_zero, hEL η_min] at hsq
    simp only [PrimalDualSystem.dualObj, PrimalDualSystem.primalObj, hConj_min, PrimalDualSystem.W_wall]
    linarith
  have hCS : ∀ J_t : L, S.IsWallFreeCurrent J_t →
      S.W_wall_conj J_t = 0 ∧ ⟪J_t, E_star⟫ ^ 2 ≤ S.J_tot E_star * ‖J_t‖ ^ 2 := by
    intro J_t hFree
    obtain ⟨_, hW0⟩ := S.W_wall_conj_of_wallFree J_t hFree
    refine ⟨hW0, ?_⟩
    by_cases hJ0 : J_t = 0
    · subst hJ0; simp
    · have hnorm_pos : 0 < ‖J_t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hJ0)
      let α : ℝ := ⟪J_t, E_star⟫ / ‖J_t‖ ^ 2
      have hFreeα : S.IsWallFreeCurrent (α • J_t) := fun η => by
        rw [real_inner_smul_left, hFree η, mul_zero]
      obtain ⟨hAdmα, hW0α⟩ := S.W_wall_conj_of_wallFree (α • J_t) hFreeα
      have hlb := hWeakDual (α • J_t) hAdmα
      simp only [PrimalDualSystem.dualObj, hW0α, sub_zero, real_inner_smul_left, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs] at hlb
      have hEval : 2 * (α * ⟪J_t, E_star⟫) - α ^ 2 * ‖J_t‖ ^ 2 =
          ⟪J_t, E_star⟫ ^ 2 / ‖J_t‖ ^ 2 := by
        dsimp [α]; field_simp; ring
      rw [hEval] at hlb
      exact (div_le_iff₀ hnorm_pos).mp hlb
  refine ⟨η_min, ⟨hJ_eq, hMin, hEL, hAdm_min, hConj_min, hWeakDual, hStrongDual, hCS⟩, ?_⟩
  rintro η' ⟨_, hMin', hEL', _, _, _, _, _⟩
  exact hUniq η' ⟨hMin', hEL'⟩

/-- **Convexity of `E_* ↦ 𝒥_tot(E_*)`** (closing remark of Lemma 2.1):
for all `E₁, E₂ ∈ L` and `a, b ≥ 0` with `a + b = 1`,
`𝒥_tot(a E₁ + b E₂) ≤ a 𝒥_tot(E₁) + b 𝒥_tot(E₂)`. -/
theorem lemma_2_1_J_tot_convex (S : PrimalDualSystem H L) :
    ConvexOn ℝ Set.univ S.J_tot := by
  refine ⟨convex_univ, fun E₁ _ E₂ _ a b ha hb hab => ?_⟩
  obtain ⟨η₁, h₁, _⟩ := lemma_2_1_primal_dual S E₁
  obtain ⟨η₂, h₂, _⟩ := lemma_2_1_primal_dual S E₂
  obtain ⟨η₃, h₃, _⟩ := lemma_2_1_primal_dual S (a • E₁ + b • E₂)
  rw [h₁.1, h₂.1, h₃.1]
  have hle : S.primalObj (a • E₁ + b • E₂) η₃ ≤
      S.primalObj (a • E₁ + b • E₂) (a • η₁ + b • η₂) := h₃.2.1 (a • η₁ + b • η₂)
  refine le_trans hle ?_
  simp only [PrimalDualSystem.primalObj, PrimalDualSystem.W_wall, smul_eq_mul]
  have hG : S.G (a • η₁ + b • η₂) = a • S.G η₁ + b • S.G η₂ := by
    rw [map_add, map_smul, map_smul]
  rw [hG]
  have hsplit : (a • E₁ + b • E₂) - (a • S.G η₁ + b • S.G η₂) =
      a • (E₁ - S.G η₁) + b • (E₂ - S.G η₂) := by
    simp only [smul_sub]; abel
  rw [hsplit]
  have hnorm_conv : ‖a • (E₁ - S.G η₁) + b • (E₂ - S.G η₂)‖ ^ 2 ≤
      a * ‖E₁ - S.G η₁‖ ^ 2 + b * ‖E₂ - S.G η₂‖ ^ 2 := by
    have hdiff : 0 ≤ a * b * ‖(E₁ - S.G η₁) - (E₂ - S.G η₂)‖ ^ 2 := by positivity
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
    rw [norm_sub_sq_real] at hdiff
    have hba : b = 1 - a := by linarith
    subst hba
    nlinarith
  have hwall_conv : S.B_wall (a • η₁ + b • η₂) (a • η₁ + b • η₂) ≤
      a * S.B_wall η₁ η₁ + b * S.B_wall η₂ η₂ := by
    have hdiff : 0 ≤ a * b * S.B_wall (η₁ - η₂) (η₁ - η₂) :=
      mul_nonneg (mul_nonneg ha hb) (S.hB_nonneg _)
    have hexp1 : S.B_wall (a • η₁ + b • η₂) (a • η₁ + b • η₂) =
        a ^ 2 * S.B_wall η₁ η₁ + 2 * a * b * S.B_wall η₁ η₂ + b ^ 2 * S.B_wall η₂ η₂ := by
      rw [S.B_wall_add_left, S.B_wall_smul_left, S.B_wall_smul_left,
        map_add, map_add, map_smul, map_smul, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, S.hB_symm η₂ η₁]
      ring
    have hexp2 : S.B_wall (η₁ - η₂) (η₁ - η₂) =
        S.B_wall η₁ η₁ - 2 * S.B_wall η₁ η₂ + S.B_wall η₂ η₂ := by
      rw [S.B_wall_sub_left, map_sub, map_sub, S.hB_symm η₂ η₁]
      ring
    rw [hexp1]; rw [hexp2] at hdiff
    have hba : b = 1 - a := by linarith
    subst hba
    nlinarith
  linarith

/-- **Separate order-theoretic pointwise-infimum monotonicity and concavity lemma** (used in
`theorem_2_b` and `theorem_5_a_translation`): if `F(x, c)` is nonnegative, pointwise monotone
nondecreasing in `c`, and pointwise affine along convex combinations on a common type `X`, then
`R(c) := inf_x F(x, c)` is monotone nondecreasing and concave in `c`. -/
theorem infimum_mono_and_concave {X C : Type*} [Nonempty X]
    (F : X → C → ℝ) (hF_nonneg : ∀ x c, 0 ≤ F x c) :
    (∀ c₁ c₂ : C, (∀ x, F x c₁ ≤ F x c₂) →
      sInf (Set.range fun x => F x c₁) ≤ sInf (Set.range fun x => F x c₂)) ∧
    (∀ (c₁ c₂ c_mix : C) (lam : ℝ), lam ∈ Set.Icc (0 : ℝ) 1 →
      (∀ x, F x c_mix = (1 - lam) * F x c₁ + lam * F x c₂) →
      (1 - lam) * sInf (Set.range fun x => F x c₁) + lam * sInf (Set.range fun x => F x c₂) ≤
        sInf (Set.range fun x => F x c_mix)) := by
  have hBdd : ∀ c, BddBelow (Set.range fun x => F x c) := fun c =>
    ⟨0, by rintro _ ⟨x, rfl⟩; exact hF_nonneg x c⟩
  constructor
  · intro c₁ c₂ hle
    exact le_csInf (Set.range_nonempty _) (by
      rintro _ ⟨x, rfl⟩
      exact le_trans (csInf_le (hBdd c₁) ⟨x, rfl⟩) (hle x))
  · intro c₁ c₂ c_mix lam hlam haff
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [haff x]
    have h1 : sInf (Set.range fun y => F y c₁) ≤ F x c₁ := csInf_le (hBdd c₁) ⟨x, rfl⟩
    have h2 : sInf (Set.range fun y => F y c₂) ≤ F x c₂ := csInf_le (hBdd c₂) ⟨x, rfl⟩
    have h1m : 0 ≤ 1 - lam := by linarith [hlam.2]
    nlinarith [hlam.1]

/-- **General order-theoretic monotonicity and concavity of infima of concave families:**
if `F(x, c)` is nonnegative, pointwise monotone nondecreasing in `c`, and pointwise concave along
convex combinations (`(1 - lam) F(x, c₁) + lam F(x, c₂) ≤ F(x, c_mix)`), then
`c ↦ inf_x F(x, c)` is monotone nondecreasing and concave. -/
theorem infimum_mono_and_concave_of_concave {X C : Type*} [Nonempty X]
    (F : X → C → ℝ) (hF_nonneg : ∀ x c, 0 ≤ F x c) :
    (∀ c₁ c₂ : C, (∀ x, F x c₁ ≤ F x c₂) →
      sInf (Set.range fun x => F x c₁) ≤ sInf (Set.range fun x => F x c₂)) ∧
    (∀ (c₁ c₂ c_mix : C) (lam : ℝ), lam ∈ Set.Icc (0 : ℝ) 1 →
      (∀ x, (1 - lam) * F x c₁ + lam * F x c₂ ≤ F x c_mix) →
      (1 - lam) * sInf (Set.range fun x => F x c₁) + lam * sInf (Set.range fun x => F x c₂) ≤
        sInf (Set.range fun x => F x c_mix)) := by
  have hBdd : ∀ c, BddBelow (Set.range fun x => F x c) := fun c =>
    ⟨0, by rintro _ ⟨x, rfl⟩; exact hF_nonneg x c⟩
  constructor
  · intro c₁ c₂ hle
    exact le_csInf (Set.range_nonempty _) (by
      rintro _ ⟨x, rfl⟩
      exact le_trans (csInf_le (hBdd c₁) ⟨x, rfl⟩) (hle x))
  · intro c₁ c₂ c_mix lam hlam hconc
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    dsimp only
    have h1 : sInf (Set.range fun y => F y c₁) ≤ F x c₁ := csInf_le (hBdd c₁) ⟨x, rfl⟩
    have h2 : sInf (Set.range fun y => F y c₂) ≤ F x c₂ := csInf_le (hBdd c₂) ⟨x, rfl⟩
    have h1m : 0 ≤ 1 - lam := by linarith [hlam.2]
    have hlin : (1 - lam) * sInf (Set.range fun y => F y c₁) +
        lam * sInf (Set.range fun y => F y c₂) ≤ (1 - lam) * F x c₁ + lam * F x c₂ := by
      nlinarith [hlam.1]
    exact le_trans hlin (hconc x)

/-- **Conductance monotonicity and concavity of `J_tot` directly from Lemma 2.1 (`PrimalDualSystem`):**
for any family `S : C → PrimalDualSystem H L` sharing a common gradient operator `G` and any
fixed electromotive field `E_star : L`, `c ↦ (S c).J_tot E_star` is monotone nondecreasing and
concave in the passive wall form `W_wall`. -/
theorem PrimalDualSystem.J_tot_mono_and_concave {C : Type*}
    (G : H →L[ℝ] L) (S : C → PrimalDualSystem H L) (hG : ∀ c, (S c).G = G)
    (E_star : L) :
    (∀ c₁ c₂ : C, (∀ η : H, (S c₁).W_wall η ≤ (S c₂).W_wall η) →
      (S c₁).J_tot E_star ≤ (S c₂).J_tot E_star) ∧
    (∀ (c₁ c₂ c_mix : C) (lam : ℝ), lam ∈ Set.Icc (0 : ℝ) 1 →
      (∀ η : H, (1 - lam) * (S c₁).W_wall η + lam * (S c₂).W_wall η ≤ (S c_mix).W_wall η) →
      (1 - lam) * (S c₁).J_tot E_star + lam * (S c₂).J_tot E_star ≤ (S c_mix).J_tot E_star) := by
  let F : H → C → ℝ := fun η c => (S c).primalObj E_star η
  have hF_nn : ∀ η c, 0 ≤ F η c := fun η c =>
    add_nonneg (sq_nonneg _) ((S c).hB_nonneg η)
  obtain ⟨hMono, hConc⟩ := infimum_mono_and_concave_of_concave F hF_nn
  constructor
  · intro c₁ c₂ hle
    exact hMono c₁ c₂ fun η => by
      dsimp [F, PrimalDualSystem.primalObj]
      rw [hG c₁, hG c₂]
      linarith [hle η]
  · intro c₁ c₂ c_mix lam hlam hwall
    exact hConc c₁ c₂ c_mix lam hlam fun η => by
      dsimp [F, PrimalDualSystem.primalObj]
      rw [hG c₁, hG c₂, hG c_mix]
      linarith [hwall η]

/-- **Joint viscous + Lemma 2.1 Joule infimum monotonicity and concavity (Theorems 2(b) and 5(a)):**
for any nonempty admissible flow class `X`, nonnegative viscous dissipation `D_visc : X → ℝ`,
EMF map `E_star : X → L`, and family `S : C → PrimalDualSystem H L` sharing `G`,
`c ↦ inf_{u ∈ X} (D_visc u + (S c).J_tot (E_star u))` is monotone nondecreasing and concave in
the passive wall bilinear form `W_wall` (without assuming `D_tot` is affine in `c`). -/
theorem primalDual_total_infimum_mono_and_concave {X C : Type*} [Nonempty X]
    (G : H →L[ℝ] L) (S : C → PrimalDualSystem H L) (hG : ∀ c, (S c).G = G)
    (D_visc : X → ℝ) (hDv : ∀ u, 0 ≤ D_visc u) (E_star : X → L) :
    let D_inf := fun c => sInf (Set.range fun u : X => D_visc u + (S c).J_tot (E_star u))
    (∀ c₁ c₂ : C, (∀ η : H, (S c₁).W_wall η ≤ (S c₂).W_wall η) → D_inf c₁ ≤ D_inf c₂) ∧
    (∀ (c₁ c₂ c_mix : C) (lam : ℝ), lam ∈ Set.Icc (0 : ℝ) 1 →
      (∀ η : H, (1 - lam) * (S c₁).W_wall η + lam * (S c₂).W_wall η ≤ (S c_mix).W_wall η) →
      (1 - lam) * D_inf c₁ + lam * D_inf c₂ ≤ D_inf c_mix) ∧
    (∀ c_ins c c_perf : C,
      (∀ η : H, (S c_ins).W_wall η ≤ (S c).W_wall η) →
      (∀ η : H, (S c).W_wall η ≤ (S c_perf).W_wall η) →
      D_inf c_ins ≤ D_inf c ∧ D_inf c ≤ D_inf c_perf) := by
  intro D_inf
  let F : X → C → ℝ := fun u c => D_visc u + (S c).J_tot (E_star u)
  have hJ_nn : ∀ c E, 0 ≤ (S c).J_tot E := fun c E =>
    le_csInf (Set.range_nonempty _) (by rintro _ ⟨η, rfl⟩; exact add_nonneg (sq_nonneg _) ((S c).hB_nonneg η))
  have hF_nn : ∀ u c, 0 ≤ F u c := fun u c => add_nonneg (hDv u) (hJ_nn c (E_star u))
  obtain ⟨hMono, hConc⟩ := infimum_mono_and_concave_of_concave F hF_nn
  refine ⟨?_, ?_, ?_⟩
  · intro c₁ c₂ hle
    exact hMono c₁ c₂ fun u => by
      dsimp [F]
      linarith [(PrimalDualSystem.J_tot_mono_and_concave G S hG (E_star u)).1 c₁ c₂ hle]
  · intro c₁ c₂ c_mix lam hlam hwall
    exact hConc c₁ c₂ c_mix lam hlam fun u => by
      dsimp [F]
      have hJ := (PrimalDualSystem.J_tot_mono_and_concave G S hG (E_star u)).2 c₁ c₂ c_mix lam hlam hwall
      linarith
  · intro c_ins c c_perf h1 h2
    refine ⟨hMono c_ins c fun u => ?_, hMono c c_perf fun u => ?_⟩
    · dsimp [F]; linarith [(PrimalDualSystem.J_tot_mono_and_concave G S hG (E_star u)).1 c_ins c h1]
    · dsimp [F]; linarith [(PrimalDualSystem.J_tot_mono_and_concave G S hG (E_star u)).1 c c_perf h2]

end PrimalDual

end LiquidMetalMHD
