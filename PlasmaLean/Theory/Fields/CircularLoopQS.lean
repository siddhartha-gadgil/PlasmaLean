/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.RegularTorus
public import PlasmaLean.Theory.Fields.CircularLoop
public import PlasmaLean.Theory.Fields.CurrentMeasure

/-!
# The circular loop is weakly quasisymmetric (paper, Example [loop])

A circular wire of radius `a > 0` in the plane `z = z₀`, centred on the `z`-axis, carries the
current `I`; its field is the filament field `loopField μ₀ I a z₀`. With the vector potential
`A x = (μ₀ I / 4π) ∫ c'(t) / |x − c(t)| dt` (`loopPotential`), the flux `P = ⟪A, K⟫`
(`loopFlux`) and `K = e_z × x` (`rotGen`):

* `fieldCurl_loopPotential`: `curl A = B` off the wire;
* `loopPotential_rot`, `loopField_rot`: `A` and `B` commute with rotations about the `z`-axis;
* `cross_loopField_rotGen`: `B × K = −∇P` off the wire;
* `weakQS_loop`: `ξ = K`, `ψ = P` solve the weak quasisymmetry equations away from the axis, the
  wire and the zeros of `B`;
* `loopField_center`, `loopField_center_ne_zero`: `B = μ₀ I / (2a) e_z` at the centre;
* `loopFlux_cyl`: the elliptic-integral formula
  `P = (μ₀ I a R / 4π) ∫₀^{2π} cos t / √(R² + a² + (z − z₀)² − 2aR cos t) dt`.

The identity `∇⟪A, K⟫ = K × curl A` uses only `DA·K = e_z × A`, the infinitesimal form of the
equivariance of `A`. The logarithmic asymptotics of `P` near the wire are in
`Theory/Fields/LoopAsymptotics`.
-/

open scoped RealInnerProductSpace Gradient
open Set MeasureTheory Filter Real

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.Loop

open PlasmaLean.Geometry PlasmaLean.Fields PlasmaLean.Contract WithLp Matrix

/-! ## Rotations about the `z`-axis -/

/-- Rotation by `θ` about the `z`-axis, as a linear isometry. -/
abbrev rot (θ : ℝ) : Space ≃ₗᵢ[ℝ] Space := PoleJet.rotZ θ

theorem rot_apply_zero (θ : ℝ) (y : Space) : rot θ y 0 = cos θ * y 0 - sin θ * y 1 := by
  change (PoleJet.rzR θ *ᵥ WithLp.ofLp y) 0 = _
  simp [PoleJet.rzR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem rot_apply_one (θ : ℝ) (y : Space) : rot θ y 1 = sin θ * y 0 + cos θ * y 1 := by
  change (PoleJet.rzR θ *ᵥ WithLp.ofLp y) 1 = _
  simp [PoleJet.rzR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem rot_apply_two (θ : ℝ) (y : Space) : rot θ y 2 = y 2 := by
  change (PoleJet.rzR θ *ᵥ WithLp.ofLp y) 2 = _
  simp [PoleJet.rzR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem rot_circularCoil (a z₀ θ s : ℝ) :
    rot θ (circularCoil a z₀ s) = circularCoil a z₀ (s + θ) := by
  refine space_ext ?_ ?_ ?_ <;>
    simp [rot_apply_zero, rot_apply_one, rot_apply_two, circularCoil, cos_add, sin_add] <;> ring

theorem rot_circularTangent (a θ s : ℝ) :
    rot θ (circularTangent a s) = circularTangent a (s + θ) := by
  refine space_ext ?_ ?_ ?_ <;>
    simp [rot_apply_zero, rot_apply_one, rot_apply_two, circularTangent, cos_add, sin_add] <;>
    ring

theorem inverseCube_rot (θ : ℝ) (r : Space) : inverseCube (rot θ r) = rot θ (inverseCube r) := by
  simp only [inverseCube, LinearIsometryEquiv.norm_map, map_smul]

theorem continuous_circularCoil (a z₀ : ℝ) : Continuous (circularCoil a z₀) :=
  continuous_iff_continuousAt.2 fun t => (circularCoil_derivative a z₀ t).continuousAt

theorem continuous_circularTangent (a : ℝ) : Continuous (circularTangent a) := by
  unfold circularTangent
  fun_prop

theorem periodic_circularTangent (a : ℝ) : Function.Periodic (circularTangent a) (2 * π) := by
  intro t
  simp [circularTangent, sin_add_two_pi, cos_add_two_pi]

/-- **Averaging over a period commutes with rotations.** -/
theorem integral_rot_shift {g : ℝ → Space} (hg : Function.Periodic g (2 * π))
    (hgc : Continuous g) (θ : ℝ) :
    ∫ t in (0 : ℝ)..2 * π, rot θ (g (t - θ)) = rot θ (∫ t in (0 : ℝ)..2 * π, g t) := by
  have hL := (rot θ).toContinuousLinearEquiv.toContinuousLinearMap.intervalIntegral_comp_comm
    (μ := volume) (f := fun t => g (t - θ)) (a := 0) (b := 2 * π)
    ((hgc.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)
  change ∫ t in (0 : ℝ)..2 * π, (rot θ).toContinuousLinearEquiv.toContinuousLinearMap
    (g (t - θ)) = _
  rw [hL, intervalIntegral.integral_comp_sub_right]
  have := hg.intervalIntegral_add_eq (-θ) 0
  rw [show (0 : ℝ) - θ = -θ by ring, show 2 * π - θ = -θ + 2 * π by ring, this, zero_add]
  rfl

/-! ## The loop, its potential and its field -/

variable {μ₀ I a z₀ : ℝ}

/-- Points off the wire. -/
def OffWire (a z₀ : ℝ) (x : Space) : Prop := ∀ t, x - circularCoil a z₀ t ≠ 0

/-- **The vector potential** `A x = (μ₀ I / 4π) ∫₀^{2π} c'(t) / |x − c(t)| dt`. -/
def loopPotential (μ₀ I a z₀ : ℝ) (x : Space) : Space :=
  (μ₀ * I / (4 * π)) • ∫ t in (0 : ℝ)..2 * π, ‖x - circularCoil a z₀ t‖⁻¹ • circularTangent a t

/-- **The flux** `P = ⟪A, K⟫ = R A_φ`. -/
def loopFlux (μ₀ I a z₀ : ℝ) (x : Space) : ℝ := ⟪loopPotential μ₀ I a z₀ x, rotGen x⟫

/-- **The field of the loop** (Biot–Savart). -/
def loopField (μ₀ I a z₀ : ℝ) : Space → Space :=
  filamentField μ₀ I (circularCoil a z₀) 0 (2 * π)

theorem deriv_circularCoil (a z₀ t : ℝ) : deriv (circularCoil a z₀) t = circularTangent a t :=
  (circularCoil_derivative a z₀ t).deriv

theorem loopField_eq (x : Space) : loopField μ₀ I a z₀ x = (μ₀ * I / (4 * π)) •
    ∫ t in (0 : ℝ)..2 * π, cross (circularTangent a t) (inverseCube (x - circularCoil a z₀ t)) := by
  simp only [loopField, filamentField, filamentKernel_eq_cross_inverseCube, deriv_circularCoil]

theorem offWire_rot {x : Space} (hx : OffWire a z₀ x) (θ : ℝ) : OffWire a z₀ (rot θ x) := by
  intro t h
  apply hx (t - θ)
  have : rot θ (x - circularCoil a z₀ (t - θ)) = 0 := by
    rw [map_sub, rot_circularCoil, sub_add_cancel]; exact h
  rw [← map_zero (rot θ)] at this
  exact (rot θ).injective this

theorem continuous_potential_integrand {x : Space} (hx : OffWire a z₀ x) :
    Continuous fun t => ‖x - circularCoil a z₀ t‖⁻¹ • circularTangent a t :=
  ((continuous_const.sub (continuous_circularCoil a z₀)).norm.inv₀
    fun t => norm_ne_zero_iff.mpr (hx t)).smul (continuous_circularTangent a)

theorem continuous_field_integrand {x : Space} (hx : OffWire a z₀ x) :
    Continuous fun t => cross (circularTangent a t) (inverseCube (x - circularCoil a z₀ t)) := by
  have h1 : Continuous fun t => inverseCube (x - circularCoil a z₀ t) :=
    inverseCube_contDiffOn.continuousOn.comp_continuous
      (continuous_const.sub (continuous_circularCoil a z₀)) fun t => hx t
  exact continuous_cross.comp ((continuous_circularTangent a).prodMk h1)

/-- **`A` commutes with rotations about the `z`-axis.** -/
theorem loopPotential_rot {x : Space} (hx : OffWire a z₀ x) (θ : ℝ) :
    loopPotential μ₀ I a z₀ (rot θ x) = rot θ (loopPotential μ₀ I a z₀ x) := by
  have hper : Function.Periodic
      (fun t => ‖x - circularCoil a z₀ t‖⁻¹ • circularTangent a t) (2 * π) := by
    intro t
    simp only [circularCoil_periodic a z₀ t, periodic_circularTangent a t]
  have hint : ∀ t, ‖rot θ x - circularCoil a z₀ t‖⁻¹ • circularTangent a t =
      rot θ (‖x - circularCoil a z₀ (t - θ)‖⁻¹ • circularTangent a (t - θ)) := by
    intro t
    rw [map_smul, rot_circularTangent, sub_add_cancel]
    congr 2
    rw [← LinearIsometryEquiv.norm_map (rot θ) (x - circularCoil a z₀ (t - θ)), map_sub,
      rot_circularCoil, sub_add_cancel]
  rw [loopPotential, loopPotential, map_smul]
  congr 1
  simp only [hint]
  exact integral_rot_shift hper (continuous_potential_integrand hx) θ

/-- **`B` commutes with rotations about the `z`-axis.** -/
theorem loopField_rot {x : Space} (hx : OffWire a z₀ x) (θ : ℝ) :
    loopField μ₀ I a z₀ (rot θ x) = rot θ (loopField μ₀ I a z₀ x) := by
  have hper : Function.Periodic
      (fun t => cross (circularTangent a t) (inverseCube (x - circularCoil a z₀ t))) (2 * π) := by
    intro t
    simp only [circularCoil_periodic a z₀ t, periodic_circularTangent a t]
  have hint : ∀ t, cross (circularTangent a t) (inverseCube (rot θ x - circularCoil a z₀ t)) =
      rot θ (cross (circularTangent a (t - θ))
        (inverseCube (x - circularCoil a z₀ (t - θ)))) := by
    intro t
    rw [PoleJet.rotZ_cross, rot_circularTangent, sub_add_cancel, ← inverseCube_rot, map_sub,
      rot_circularCoil, sub_add_cancel]
  rw [loopField_eq, loopField_eq, map_smul]
  congr 1
  simp only [hint]
  exact integral_rot_shift hper (continuous_field_integrand hx) θ

/-! ## `curl A = B` -/

theorem contDiffOn_invNorm : ContDiffOn ℝ 1 (fun r : Space => ‖r‖⁻¹) {r | r ≠ 0} := fun _ hr =>
  ((contDiffAt_norm ℝ hr).inv (norm_ne_zero_iff.mpr hr)).contDiffWithinAt

theorem fderiv_invNorm_apply {r : Space} (hr : r ≠ 0) (v : Space) :
    fderiv ℝ (fun r : Space => ‖r‖⁻¹) r v = ⟪-inverseCube r, v⟫ := by
  have h : HasFDerivAt (fun r : Space => ‖r‖⁻¹)
      ((-(‖r‖ ^ 2)⁻¹) • fderiv ℝ (fun x : Space => ‖x‖) r) r :=
    (hasDerivAt_inv (norm_ne_zero_iff.mpr hr)).comp_hasFDerivAt r
      (norm_differentiable hr).hasFDerivAt
  have hn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  rw [h.fderiv, smul_apply, smul_eq_mul, fderiv_norm_apply hr, inverseCube, inner_neg_left,
    real_inner_smul_left]
  field_simp

/-- The curl of `v ↦ ⟪g, v⟫ w` is `g × w`. -/
theorem curl_of_inner_smul (L : Space →L[ℝ] Space) (g w : Space)
    (hL : ∀ v, L v = ⟪g, v⟫ • w) : curl L = cross g w := by
  obtain ⟨h0, h1, h2⟩ := curl_coords L
  obtain ⟨c0, c1, c2⟩ := cross_coords g w
  refine space_ext ?_ ?_ ?_
  · rw [h0, hL, hL, c0]; simp
  · rw [h1, hL, hL, c1]; simp
  · rw [h2, hL, hL, c2]; simp

theorem cross_neg_left' (u w : Space) : cross (-u) w = cross w u := by
  refine space_ext ?_ ?_ ?_ <;> simp [cross, cross_apply] <;> ring

theorem hasFDerivAt_loopPotential {x : Space} (hx : OffWire a z₀ x) :
    HasFDerivAt (loopPotential μ₀ I a z₀) ((μ₀ * I / (4 * π)) •
      ∫ t in (0 : ℝ)..2 * π, (ContinuousLinearMap.toSpanSingleton ℝ (circularTangent a t)).comp
        (fderiv ℝ (fun r : Space => ‖r‖⁻¹) (x - circularCoil a z₀ t))) x := by
  have hA : ContinuousOn (fun t => ContinuousLinearMap.toSpanSingleton ℝ (circularTangent a t))
      (uIcc 0 (2 * π)) :=
    ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := Space)).continuous.comp
      (continuous_circularTangent a)).continuousOn
  have h := hasFDerivAt_intervalIntegral_comp_sub (fun r : Space => ‖r‖⁻¹)
    (isOpen_ne (x := (0 : Space))) contDiffOn_invNorm
    (continuous_circularCoil a z₀).continuousOn hA (x := x) (fun t _ => hx t)
  convert h.const_smul (μ₀ * I / (4 * π)) using 1
  funext y
  simp [loopPotential, ContinuousLinearMap.toSpanSingleton_apply]

theorem continuous_potential_deriv_integrand {x : Space} (hx : OffWire a z₀ x) :
    Continuous fun t => (ContinuousLinearMap.toSpanSingleton ℝ (circularTangent a t)).comp
      (fderiv ℝ (fun r : Space => ‖r‖⁻¹) (x - circularCoil a z₀ t)) := by
  have hD : Continuous fun t => fderiv ℝ (fun r : Space => ‖r‖⁻¹) (x - circularCoil a z₀ t) :=
    (contDiffOn_invNorm.continuousOn_fderiv_of_isOpen (isOpen_ne (x := (0 : Space)))
      le_rfl).comp_continuous (continuous_const.sub (continuous_circularCoil a z₀))
      fun t => hx t
  exact ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := Space)).continuous.comp
    (continuous_circularTangent a)).clm_comp hD

/-- **`curl A = B` off the wire.** -/
theorem curl_fderiv_loopPotential {x : Space} (hx : OffWire a z₀ x) :
    curl (fderiv ℝ (loopPotential μ₀ I a z₀) x) = loopField μ₀ I a z₀ x := by
  rw [(hasFDerivAt_loopPotential hx).fderiv, curl, map_smul,
    ← ContinuousLinearMap.intervalIntegral_comp_comm _
      ((continuous_potential_deriv_integrand hx).intervalIntegrable _ _), loopField_eq]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  change curl _ = _
  rw [curl_of_inner_smul _ (-inverseCube (x - circularCoil a z₀ t)) (circularTangent a t)
    fun v => by
      simp [ContinuousLinearMap.toSpanSingleton_apply, fderiv_invNorm_apply (hx t)],
    cross_neg_left']

theorem fieldCurl_loopPotential {x : Space} (hx : OffWire a z₀ x) :
    Vacuum.fieldCurl (loopPotential μ₀ I a z₀) x = loopField μ₀ I a z₀ x := by
  rw [Vacuum.fieldCurl, Forms.curlOp_eq_curl, curl_fderiv_loopPotential hx]

/-! ## `B × K = −∇P` -/

/-- The infinitesimal equivariance `DA·K = e_z × A`. -/
theorem fderiv_loopPotential_rotGen {x : Space} (hx : OffWire a z₀ x) :
    fderiv ℝ (loopPotential μ₀ I a z₀) x (rotGen x) = rotGen (loopPotential μ₀ I a z₀ x) := by
  have hA := (hasFDerivAt_loopPotential (μ₀ := μ₀) (I := I) hx).differentiableAt.hasFDerivAt
  have h1 := HasFDerivAt.comp_hasDerivAt_of_eq 0 hA (PoleJet.hasDerivAt_rotZ x)
    (PoleJet.rotZ_zero x).symm
  have heq : (loopPotential μ₀ I a z₀ ∘ fun θ => PoleJet.rotZ θ x) =
      fun θ => PoleJet.rotZ θ (loopPotential μ₀ I a z₀ x) :=
    funext fun θ => loopPotential_rot hx θ
  rw [heq] at h1
  exact h1.unique (PoleJet.hasDerivAt_rotZ _)

theorem hasFDerivAt_loopFlux {x : Space} (hx : OffWire a z₀ x) :
    HasFDerivAt (loopFlux μ₀ I a z₀)
      ((fderivInnerCLM ℝ (loopPotential μ₀ I a z₀ x, crossBilinear (basis 2) x)).comp
        ((fderiv ℝ (loopPotential μ₀ I a z₀) x).prod (crossBilinear (basis 2)))) x :=
  (hasFDerivAt_loopPotential hx).differentiableAt.hasFDerivAt.inner ℝ
    (crossBilinear (basis 2)).hasFDerivAt

theorem inner_cross_ez_add (A v : Space) : ⟪A, cross (basis 2) v⟫ + ⟪rotGen A, v⟫ = 0 := by
  simp [rotGen, cross, cross_apply, PiLp.inner_apply, Fin.sum_univ_three]

theorem inner_cross_cyc (c v K : Space) : ⟪c, cross v K⟫ = ⟪cross K c, v⟫ := by
  simp [cross, cross_apply, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- **`∇P = K × B`.** -/
theorem gradient_loopFlux {x : Space} (hx : OffWire a z₀ x) :
    ∇ (loopFlux μ₀ I a z₀) x = cross (rotGen x) (loopField μ₀ I a z₀ x) := by
  refine ext_inner_right ℝ fun v => ?_
  rw [← fderiv_apply_eq_inner', (hasFDerivAt_loopFlux hx).fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply]
  have h1 := Forms.inner_sub_inner_eq_curlOp (fderiv ℝ (loopPotential μ₀ I a z₀) x) v (rotGen x)
  rw [Forms.curlOp_eq_curl, curl_fderiv_loopPotential hx, fderiv_loopPotential_rotGen hx,
    inner_cross_cyc] at h1
  have h2 := inner_cross_ez_add (loopPotential μ₀ I a z₀ x) v
  change ⟪loopPotential μ₀ I a z₀ x, cross (basis 2) v⟫ +
    ⟪fderiv ℝ (loopPotential μ₀ I a z₀) x v, rotGen x⟫ = _
  linarith

theorem cross_anticomm'' (u w : Space) : cross u w = -cross w u := by
  refine space_ext ?_ ?_ ?_ <;> simp [cross, cross_apply] <;> ring

/-- **`B × K = −∇P`** off the wire (paper, Example [loop]). -/
theorem cross_loopField_rotGen {x : Space} (hx : OffWire a z₀ x) :
    cross (loopField μ₀ I a z₀ x) (rotGen x) = -∇ (loopFlux μ₀ I a z₀) x := by
  rw [gradient_loopFlux hx, cross_anticomm'']

/-! ## Weak quasisymmetry -/

theorem differentiableAt_loopField {x : Space} (hx : OffWire a z₀ x) :
    DifferentiableAt ℝ (loopField μ₀ I a z₀) x := by
  set Ω := (circularCoil a z₀ '' uIcc 0 (2 * π))ᶜ with hΩ
  have hΩo : IsOpen Ω :=
    (isCompact_uIcc.image (continuous_circularCoil a z₀)).isClosed.isOpen_compl
  have hxΩ : x ∈ Ω := by
    rintro ⟨t, -, ht⟩
    exact hx t (by rw [ht, sub_self])
  have hsep : ∀ y ∈ Ω, ∀ t ∈ uIcc (0 : ℝ) (2 * π), y - circularCoil a z₀ t ≠ 0 :=
    fun y hy t ht h => hy ⟨t, ht, (sub_eq_zero.mp h).symm⟩
  have hd : ContinuousOn (deriv (circularCoil a z₀)) (uIcc 0 (2 * π)) := by
    rw [show deriv (circularCoil a z₀) = circularTangent a from funext (deriv_circularCoil a z₀)]
    exact (continuous_circularTangent a).continuousOn
  exact ((filamentField_contDiffOn μ₀ I (circularCoil a z₀) 0 (2 * π) hΩo
    (continuous_circularCoil a z₀).continuousOn hd hsep).contDiffAt
      (hΩo.mem_nhds hxΩ)).differentiableAt (by simp)

/-- The region of the example: off the wire, off the axis, and off the zeros of `B`. -/
def loopRegion (μ₀ I a z₀ : ℝ) : Set Space :=
  {x | OffWire a z₀ x ∧ 0 < x 0 ^ 2 + x 1 ^ 2 ∧ loopField μ₀ I a z₀ x ≠ 0}

/-- **The circular loop is weakly quasisymmetric** away from the axis, the wire and the zeros of
`B`, with generator `ξ = K = e_z × x` and flux `ψ = P = ⟪A, K⟫` (paper, Example [loop]). -/
theorem weakQS_loop : WeakQS (loopField μ₀ I a z₀) rotGen (loopFlux μ₀ I a z₀)
    (loopRegion μ₀ I a z₀) where
  normB_diff x hx := (differentiableAt_loopField hx.1).norm ℝ hx.2.2
  xi_diff x _ := rotGen_differentiableAt x
  psi_diff x hx := (hasFDerivAt_loopFlux hx.1).differentiableAt
  xi_ne x hx := rotGen_ne_zero hx.2.1
  div_free x _ := rotGen_divergence x
  cross_eq x hx := cross_loopField_rotGen hx.1
  qs x hx := qsError_eq_zero_of_invariant (fun θ => PoleJet.rotZ θ x) (PoleJet.rotZ_zero x)
    (PoleJet.hasDerivAt_rotZ x) ((differentiableAt_loopField hx.1).norm ℝ hx.2.2)
    fun θ => by
      change ‖loopField μ₀ I a z₀ (rot θ x)‖ = _
      rw [loopField_rot hx.1, LinearIsometryEquiv.norm_map]

/-! ## The field at the centre -/

/-- **`B = μ₀ I / (2a) e_z` at the centre of the loop.** -/
theorem loopField_center (ha : 0 < a) (μ₀ I z₀ : ℝ) :
    loopField μ₀ I a z₀ (axisPoint z₀) = axisPoint (μ₀ * I / (2 * a)) := by
  rw [loopField, circularCoil_axis_field ha]
  congr 1
  rw [sub_self, zero_pow two_ne_zero, add_zero, Real.sqrt_sq ha.le]
  field_simp

theorem loopField_center_ne_zero (ha : 0 < a) {μ₀ I : ℝ} (hμ : μ₀ ≠ 0) (hI : I ≠ 0) (z₀ : ℝ) :
    loopField μ₀ I a z₀ (axisPoint z₀) ≠ 0 := by
  rw [loopField_center ha]
  intro h
  have h2 : μ₀ * I / (2 * a) = 0 := by simpa [axisPoint] using congrArg (fun v : Space => v 2) h
  exact div_ne_zero (mul_ne_zero hμ hI) (by positivity) h2

/-! ## The elliptic-integral formula for the flux -/

/-- **`P` as an elliptic integral** (paper, Example [loop]): at `x = (R cos φ, R sin φ, z)` off
the wire, `P = (μ₀ I a R / 4π) ∫₀^{2π} cos t / √(R² + a² + (z − z₀)² − 2aR cos t) dt`. -/
theorem loopFlux_cyl {R φ z : ℝ} (hx : OffWire a z₀ (cylPoint R φ z)) :
    loopFlux μ₀ I a z₀ (cylPoint R φ z) = μ₀ * I * a * R / (4 * π) *
      ∫ t in (0 : ℝ)..2 * π, cos t / √(R ^ 2 + a ^ 2 + (z - z₀) ^ 2 - 2 * a * R * cos t) := by
  set h : ℝ → ℝ := fun t => cos t / √(R ^ 2 + a ^ 2 + (z - z₀) ^ 2 - 2 * a * R * cos t)
    with hh
  have hper : Function.Periodic h (2 * π) := fun t => by simp only [hh, cos_add_two_pi]
  have hpt : ∀ t, ⟪rotGen (cylPoint R φ z), ‖cylPoint R φ z - circularCoil a z₀ t‖⁻¹ •
      circularTangent a t⟫ = a * R * h (t - φ) := by
    intro t
    have hn : ‖cylPoint R φ z - circularCoil a z₀ t‖ =
        √(R ^ 2 + a ^ 2 + (z - z₀) ^ 2 - 2 * a * R * cos (t - φ)) := by
      rw [EuclideanSpace.norm_eq]
      congr 1
      simp [Fin.sum_univ_three, cylPoint, circularCoil, cos_sub]
      linear_combination R ^ 2 * sin_sq_add_cos_sq φ + a ^ 2 * sin_sq_add_cos_sq t
    rw [real_inner_smul_right, hn, hh]
    simp only
    rw [div_eq_mul_inv, cos_sub]
    have hK : ⟪rotGen (cylPoint R φ z), circularTangent a t⟫ =
        a * R * (cos t * cos φ + sin t * sin φ) := by
      simp [rotGen, cross, cross_apply, PiLp.inner_apply, Fin.sum_univ_three, cylPoint,
        circularTangent]
      ring
    rw [hK]
    ring
  rw [loopFlux, loopPotential, real_inner_smul_left, real_inner_comm,
    ← innerSL_apply_apply (𝕜 := ℝ) (rotGen (cylPoint R φ z)),
    ← ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ (rotGen (cylPoint R φ z)))
      ((continuous_potential_integrand hx).intervalIntegrable _ _)]
  simp only [innerSL_apply_apply, hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right,
    show (0 : ℝ) - φ = -φ by ring, show 2 * π - φ = -φ + 2 * π by ring,
    hper.intervalIntegral_add_eq (-φ) 0, zero_add]
  ring

end PlasmaLean.Fields.Loop
