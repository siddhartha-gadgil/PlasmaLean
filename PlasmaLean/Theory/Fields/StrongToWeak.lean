/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.QSLinearSystem

/-!
# Strong quasisymmetry implies weak quasisymmetry

A vacuum field `B`, nowhere zero on an open set `T`, is *strongly quasisymmetric* there with
generator `u` if `u` is a nowhere-zero differentiable field, `ψ` is `C²`, `C_s` is a
differentiable function of one variable, and on `T`
`B × u = ∇ψ`, `B · u = C_s(ψ)`, `div u = 0`.

* `divergence_fqsGenFun_of_hasFDerivAt`: the divergence of `(G × B + c B)/|B|²` for a variable
  coefficient `c` whose derivative vanishes along `B`;
* `StrongQS.inner_gradient_fieldQ_eq_zero`: then `u · ∇|B|² = 0` on `T`;
* `StrongQS.weakQS` (`strong_to_weak`): `B` is weakly quasisymmetric on `T` with generator
  `ξ = -u` and the same `ψ`.

The proof (exterior-rigidity paper, Prop. [strong]): `u = v/q` with
`v = ∇ψ × B + C_s(ψ) B`, `div v = 0`, so `0 = div u = -(u · ∇q)/q`.
-/

open scoped RealInnerProductSpace Topology
open InnerProductSpace Filter

public section
noncomputable section

namespace PlasmaLean.Fields.QSLinear
open PlasmaLean.Fields PlasmaLean.Vacuum

/-- A linear functional in coordinates. -/
theorem clm_functional_coords (L : Space →L[ℝ] ℝ) (v : Space) :
    L v = v 0 * L (basis 0) + v 1 * L (basis 1) + v 2 * L (basis 2) := by
  have hv : v = v 0 • basis 0 + v 1 • basis 1 + v 2 • basis 2 :=
    space_ext (by simp) (by simp) (by simp)
  conv_lhs => rw [hv]
  simp [map_add, map_smul]

/-- **Divergence of the generator with a variable coefficient.** As
`divergence_fqsGen_of_hasFDerivAt`, for `y ↦ (G y × B y + c y B y)/|B y|²` where `c` has
derivative `Dc` at `x` with `Dc (B x) = 0`. -/
theorem divergence_fqsGenFun_of_hasFDerivAt {B G : Space → Space} {c : Space → ℝ}
    {DB DG : Space →L[ℝ] Space} {Dc : Space →L[ℝ] ℝ} {x : Space} (hB : HasFDerivAt B DB x)
    (hG : HasFDerivAt G DG x) (hc : HasFDerivAt c Dc x) (hBc : curlOp DB = 0)
    (hBd : divOp DB = 0) (hGc : curlOp DG = 0) (hne : B x ≠ 0) (hcB : Dc (B x) = 0) :
    ∃ Du : Space →L[ℝ] Space, HasFDerivAt (fun y => fqsVec (B y) (G y) (c y)) Du x ∧
      divOp Du = -(2 * ⟪B x, DB (cross (G x) (B x))⟫ + c x * (2 * ⟪B x, DB (B x)⟫)) /
        ⟪B x, B x⟫ ^ 2 := by
  obtain ⟨Du0, hU0, hdiv0⟩ := divergence_fqsGen_of_hasFDerivAt hB hG hBc hBd hGc hne (c x)
  have hQ0 := inner_self_ne_zero' hne
  have hW := ((hasFDerivAt_inv hQ0).comp x (hB.inner ℝ hB)).smul hB
  have hS := (hc.sub_const (c x)).smul hW
  have hfun : (fun y => fqsVec (B y) (G y) (c y)) =
      (fun y => fqsVec (B y) (G y) (c x)) +
        fun y => (c y - c x) • (((fun t => t⁻¹) ∘ fun t => ⟪B t, B t⟫) • B) y := by
    funext y
    simp only [fqsVec, Pi.add_apply, Pi.smul_apply', Function.comp_apply, smul_add, smul_smul]
    rw [add_assoc, ← add_smul]
    congr 2
    ring
  rw [hfun]
  refine ⟨_, hU0.add hS, ?_⟩
  rw [← hdiv0]
  rw [clm_functional_coords] at hcB
  have hcB' : B x 0 * Dc (coordVec 0) + B x 1 * Dc (coordVec 1) + B x 2 * Dc (coordVec 2) = 0 :=
    hcB
  simp only [divOp_apply, add_apply, PiLp.add_apply, sub_self, zero_smul, zero_add,
    ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, Pi.smul_apply', Function.comp_apply,
    smul_eq_mul]
  linear_combination (⟪B x, B x⟫)⁻¹ * hcB'

/-- **Strong quasisymmetry on `T`** (exterior-rigidity paper, §[setting]): a nowhere-zero
differentiable generator `u`, a `C²` potential `ψ` and a differentiable function `C_s` of one
variable with `B × u = ∇ψ`, `B · u = C_s(ψ)` and `div u = 0` on `T`. -/
structure StrongQS (B u : Space → Space) (ψ : Space → ℝ) (Cs : ℝ → ℝ) (T : Set Space) :
    Prop where
  /-- The generator is differentiable on `T`. -/
  u_diff : ∀ x ∈ T, DifferentiableAt ℝ u x
  /-- The generator does not vanish on `T`. -/
  u_ne : ∀ x ∈ T, u x ≠ 0
  /-- The potential is `C²` on `T`. -/
  psi_contDiff : ∀ x ∈ T, ContDiffAt ℝ 2 ψ x
  /-- `C_s` is differentiable. -/
  Cs_diff : Differentiable ℝ Cs
  /-- `B × u = ∇ψ`. -/
  cross_eq : ∀ x ∈ T, cross (B x) (u x) = gradient ψ x
  /-- `B · u = C_s(ψ)`. -/
  inner_eq : ∀ x ∈ T, ⟪B x, u x⟫ = Cs (ψ x)
  /-- `div u = 0`. -/
  div_eq : ∀ x ∈ T, fieldDiv u x = 0

/-- **Strong quasisymmetry makes `u` preserve `|B|²`** (paper, Prop. [strong], first part): for
a vacuum field nowhere zero on the open set `T ⊆ D`, `u · ∇|B|² = 0` on `T`. -/
theorem StrongQS.inner_gradient_fieldQ_eq_zero {D T : Set Space} {B u : Space → Space}
    {ψ : Space → ℝ} {Cs : ℝ → ℝ} (h : StrongQS B u ψ Cs T) (hB : VacuumField D B)
    (hTD : T ⊆ D) (hT : IsOpen T) (hne : ∀ x ∈ T, B x ≠ 0) {x : Space} (hx : x ∈ T) :
    ⟪gradient (fieldQ B) x, u x⟫ = 0 := by
  have hBx : DifferentiableAt ℝ B x :=
    (hB.contDiffOn.contDiffAt (hB.isOpen.mem_nhds (hTD hx))).differentiableAt (by norm_num)
  have hψ := h.psi_contDiff x hx
  have hG := hasFDerivAt_gradient hψ
  have hc : HasFDerivAt (fun y => Cs (ψ y))
      ((fderiv ℝ Cs (ψ x)).comp (fderiv ℝ ψ x)) x :=
    (h.Cs_diff (ψ x)).hasFDerivAt.comp x (hψ.differentiableAt (by norm_num)).hasFDerivAt
  have hperp := (eq_fqsVec_of_cross_of_inner (hne x hx) (h.cross_eq x hx) (h.inner_eq x hx)).2
  have hcB : ((fderiv ℝ Cs (ψ x)).comp (fderiv ℝ ψ x)) (B x) = 0 := by
    have h0 : fderiv ℝ ψ x (B x) = 0 := by
      rw [← inner_gradient_left, real_inner_comm]; exact hperp
    rw [ContinuousLinearMap.comp_apply, h0, map_zero]
  obtain ⟨Du, hU, hdivU⟩ := divergence_fqsGenFun_of_hasFDerivAt hBx.hasFDerivAt hG hc
    (hB.curl_eq_zero x (hTD hx)) (hB.div_eq_zero x (hTD hx))
    (by rw [← hG.fderiv]; exact curlOp_fderiv_gradient hψ) (hne x hx) hcB
  have heq : u =ᶠ[𝓝 x] fun y => fqsVec (B y) (gradient ψ y) (Cs (ψ y)) := by
    filter_upwards [hT.mem_nhds hx] with y hy
    exact (eq_fqsVec_of_cross_of_inner (hne y hy) (h.cross_eq y hy) (h.inner_eq y hy)).1
  have hdiv := h.div_eq x hx
  rw [fieldDiv, heq.fderiv_eq, hU.fderiv, hdivU, div_eq_zero_iff, neg_eq_zero] at hdiv
  have hQ0 := inner_self_ne_zero' (hne x hx)
  have hnum := hdiv.resolve_right (pow_ne_zero 2 hQ0)
  have hux : u x = fqsVec (B x) (gradient ψ x) (Cs (ψ x)) := heq.self_of_nhds
  rw [inner_gradient_fieldQ hBx.hasFDerivAt, hux, fqsVec, map_smul, map_add,
    map_smul, inner_smul_right, inner_add_right, inner_smul_right]
  linear_combination (⟪B x, B x⟫)⁻¹ * hnum

/-- **Strong quasisymmetry implies weak quasisymmetry** (paper, Prop. [strong]): a vacuum field
nowhere zero on the open set `T ⊆ D` and strongly quasisymmetric there with generator `u` is
weakly quasisymmetric on `T` with generator `ξ = -u` and the same potential `ψ`. -/
theorem StrongQS.weakQS {D T : Set Space} {B u : Space → Space} {ψ : Space → ℝ} {Cs : ℝ → ℝ}
    (h : StrongQS B u ψ Cs T) (hB : VacuumField D B) (hTD : T ⊆ D) (hT : IsOpen T)
    (hne : ∀ x ∈ T, B x ≠ 0) : WeakQS B (-u) ψ T := by
  have hBx : ∀ x ∈ T, DifferentiableAt ℝ B x := fun x hx =>
    (hB.contDiffOn.contDiffAt (hB.isOpen.mem_nhds (hTD hx))).differentiableAt (by norm_num)
  have hn : ∀ x ∈ T, DifferentiableAt ℝ (fun y => ‖B y‖) x := fun x hx =>
    (hBx x hx).norm ℝ (hne x hx)
  refine ⟨hn, fun x hx => (h.u_diff x hx).neg,
    fun x hx => (h.psi_contDiff x hx).differentiableAt (by norm_num),
    fun x hx => neg_ne_zero.mpr (h.u_ne x hx), fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have e : fderiv ℝ (-u) x = -fderiv ℝ u x := fderiv_neg (f := u)
    have e2 : divergence (-fderiv ℝ u x) = -divergence (fderiv ℝ u x) :=
      map_neg divergenceCLM _
    rw [e, e2, ← divOp_eq_divergence, ← fieldDiv, h.div_eq x hx, neg_zero]
  · rw [← h.cross_eq x hx]
    ext i
    fin_cases i <;> simp <;> ring
  · have h0 := h.inner_gradient_fieldQ_eq_zero hB hTD hT hne hx
    have hsq : fieldQ B = fun y => ‖B y‖ ^ 2 := funext (fieldQ_eq_norm_sq B)
    rw [inner_gradient_left, hsq, ((hn x hx).hasFDerivAt.pow 2).fderiv] at h0
    simp only [smul_apply, smul_eq_mul] at h0
    have hb : ‖B x‖ ≠ 0 := norm_ne_zero_iff.mpr (hne x hx)
    rw [qsError, Pi.neg_apply, map_neg, neg_eq_zero]
    rcases mul_eq_zero.mp h0 with h1 | h1
    · simp [hb] at h1
    · exact h1

/-- **`strong_to_weak`** (paper, Prop. [strong]): both conclusions together. -/
theorem strong_to_weak {D T : Set Space} {B u : Space → Space} {ψ : Space → ℝ} {Cs : ℝ → ℝ}
    (h : StrongQS B u ψ Cs T) (hB : VacuumField D B) (hTD : T ⊆ D) (hT : IsOpen T)
    (hne : ∀ x ∈ T, B x ≠ 0) :
    (∀ x ∈ T, ⟪gradient (fieldQ B) x, u x⟫ = 0) ∧ WeakQS B (-u) ψ T :=
  ⟨fun _ hx => h.inner_gradient_fieldQ_eq_zero hB hTD hT hne hx, h.weakQS hB hTD hT hne⟩

end PlasmaLean.Fields.QSLinear
