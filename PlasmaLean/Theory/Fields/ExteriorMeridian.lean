/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.ExteriorSolidTorus
public import PlasmaLean.Theory.Fields.ExteriorOrbitPeriod

/-!
# The circulation around a meridian when the solid torus is current-free

The last assertion of Theorem 1.2 of the illustrated exterior-rigidity manuscript
(Gadgil–Pingali, `sources/ExteriorRigidity-illustrated.tex`): if `V ⊂ D`, only the case of the
longitude is possible. The manuscript applies Stokes' theorem on a disc in `V` bounded by the line.

Here we use a meridian disc instead. When the solid torus lies in the current-free region, the
form `B♭` pulled back to the meridian disc `w ↦ Ψ (w, φ₀)` is closed on a slightly larger disc,
hence exact (`exists_primitive_pullback_on`). So the circulation of `B` around the meridian
vanishes: a primitive `U` of `B♭` on the parameter plane satisfies `U (p + (1, 0)) = U p`
(`SolidTorusMap.primitive_add_meridian`). A closed line has circulation equal to its period, so
it cannot have class `±μ`.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped RealInnerProductSpace

namespace PlasmaLean.Fields.MagTorus

open PlasmaLean.Vacuum PlasmaLean.Fields PlasmaLean.Fields.PoleJet PlasmaLean.Fields.TorusFlow
open PlasmaLean.Forms

/-- **Poincaré lemma on a convex open set.** If `G` has symmetric derivative on an open set
containing the image of the convex open set `s` under the `C²` map `Fd`, then `Fd^*(G♭)` has a
primitive on `s`. -/
theorem exists_primitive_pullback_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) (hso : IsOpen s) {Fd : E → Space} (hF : ContDiff ℝ 2 Fd)
    {G : Space → Space} {G' : Space → Space →L[ℝ] Space} {O : Set Space}
    (hFO : ∀ x ∈ s, Fd x ∈ O) (hG : ∀ z ∈ O, HasFDerivAt G (G' z) z)
    (hsym : ∀ z ∈ O, ∀ u v, ⟪G' z u, v⟫ = ⟪G' z v, u⟫) :
    ∃ U : E → ℝ, ∀ x ∈ s, HasFDerivAt U ((innerSL ℝ (G (Fd x))).comp (fderiv ℝ Fd x)) x := by
  have hd : ∀ x, HasFDerivAt (fderiv ℝ Fd) (fderiv ℝ (fderiv ℝ Fd) x) x := fun x =>
    (((hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x).hasFDerivAt
  have hc : ∀ x ∈ s, HasFDerivAt (fun x => innerSL ℝ (G (Fd x)))
      ((innerSL ℝ).comp ((G' (Fd x)).comp (fderiv ℝ Fd x))) x := fun x hx =>
    (innerSL ℝ).hasFDerivAt.comp x ((hG _ (hFO x hx)).comp x
      ((hF.differentiable (by norm_num)) x).hasFDerivAt)
  have hω : ∀ x ∈ s, HasFDerivAt (fun x => (innerSL ℝ (G (Fd x))).comp (fderiv ℝ Fd x)) _ x :=
    fun x hx => (hc x hx).clm_comp (hd x)
  exact hs.exists_forall_hasFDerivAt_of_fderiv_symmetric hso
    (fun x hx => (hω x hx).differentiableAt.differentiableWithinAt) (fun x hx u v => by
      rw [(hω x hx).fderiv]
      have hsy := (hF.contDiffAt (x := x)).isSymmSndFDerivAt (n := 2) (by simp) u v
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, innerSL_apply_apply]
      rw [hsy, hsym _ (hFO x hx)])

variable {D : Set Space} {B : Space → Space} {a c : Space} {Ψ : ℂ × ℝ → Space}

namespace SolidTorusMap

variable (hΨ : SolidTorusMap Ψ)
include hΨ

/-- The first partial derivative of the boundary parametrization. -/
theorem fderiv_torusParam_one_zero (p : P) :
    fderiv ℝ (torusParam Ψ) p (1, 0) =
      fderiv ℝ Ψ ((turn p.1 : ℂ), p.2) (2 * Real.pi * Complex.I * (turn p.1 : ℂ), 0) := by
  set x : ℂ × ℝ := ((turn p.1 : ℂ), p.2)
  set c : ℂ := 2 * Real.pi * Complex.I * (turn p.1 : ℂ)
  set J : P →L[ℝ] ℂ × ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight c).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hΨd : HasFDerivAt Ψ (fderiv ℝ Ψ x) x :=
    ((hΨ.contDiff.differentiable (by norm_num)) x).hasFDerivAt
  have hj : HasFDerivAt (fun q : P => ((turn q.1 : ℂ), q.2)) J p :=
    (((hasDerivAt_turn p.1).hasFDerivAt.comp p hasFDerivAt_fst)).prodMk hasFDerivAt_snd
  have hF : fderiv ℝ (torusParam Ψ) p = (fderiv ℝ Ψ x).comp J := (hΨd.comp p hj).fderiv
  rw [hF, ContinuousLinearMap.comp_apply]
  congr 1
  simp [J]

/-- **The circulation around a meridian vanishes when `V ⊂ D`.** -/
theorem primitive_add_meridian (hR : RotationSymmetry D B a c) (hVD : range (solidMap Ψ) ⊆ D)
    {U : P → ℝ} (hU : ∀ p, HasFDerivAt U (betaT B (torusParam Ψ) p) p) (p : P) :
    U (p + (1, 0)) = U p := by
  set Dm : ℂ → Space := fun w => Ψ (w, p.2)
  have hDm : ContDiff ℝ 2 Dm := hΨ.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have hO : IsOpen (Dm ⁻¹' D) := hR.vac.isOpen.preimage hDm.continuous
  have hK : closedBall (0 : ℂ) 1 ⊆ Dm ⁻¹' D := fun w hw => by
    have := hΨ.solidMap_turn ⟨w, hw⟩ p.2
    exact hVD ⟨_, this⟩
  obtain ⟨δ, hδ, hth⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hO hK
  rw [thickening_closedBall hδ zero_le_one] at hth
  obtain ⟨G, hG⟩ := exists_primitive_pullback_on (convex_ball (0 : ℂ) (δ + 1)) isOpen_ball hDm
    (fun w hw => hth hw) (fun z hz => MagneticTorus.hasFDerivAt_B hR hz)
    (fun z hz u v => (curlOp_eq_zero_iff_inner _).1 (hR.vac.curl_eq_zero z hz) u v)
  -- the two functions of `t` with the same derivative
  have hmem : ∀ t : ℝ, (turn (p.1 + t) : ℂ) ∈ ball (0 : ℂ) (δ + 1) := fun t => by
    rw [mem_ball_zero_iff, Circle.norm_coe]; linarith
  have hg : ∀ t, HasDerivAt (fun t : ℝ => U (p + (t, 0)))
      (⟪B (torusParam Ψ (p + (t, 0))), fderiv ℝ (torusParam Ψ) (p + (t, 0)) (1, 0)⟫) t :=
    fun t => by
      have h1 : HasDerivAt (fun t : ℝ => p + ((t, 0) : P)) (1, 0) t :=
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))).const_add p
      exact (hU _).comp_hasDerivAt t h1
  have hh : ∀ t, HasDerivAt (fun t : ℝ => G (turn (p.1 + t)))
      (⟪B (torusParam Ψ (p + (t, 0))), fderiv ℝ (torusParam Ψ) (p + (t, 0)) (1, 0)⟫) t :=
    fun t => by
      have h1 : HasDerivAt (fun t : ℝ => (turn (p.1 + t) : ℂ))
          (2 * Real.pi * Complex.I * (turn (p.1 + t) : ℂ)) t := by
        exact (hasDerivAt_turn (p.1 + t)).comp_const_add p.1 t
      have h2 := (hG _ (hmem t)).comp_hasDerivAt t h1
      refine h2.congr_deriv ?_
      have hDmd : HasFDerivAt Dm ((fderiv ℝ Ψ ((turn (p.1 + t) : ℂ), p.2)).comp
          ((ContinuousLinearMap.id ℝ ℂ).prod 0)) (turn (p.1 + t) : ℂ) :=
        ((hΨ.contDiff.differentiable (by norm_num)) _).hasFDerivAt.comp _
          ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))
      rw [hDmd.fderiv, hΨ.fderiv_torusParam_one_zero]
      simp [torusParam, Dm]
  have hd : ∀ t, HasDerivAt (fun t : ℝ => U (p + (t, 0)) - G (turn (p.1 + t))) 0 t :=
    fun t => by
      have h := (hg t).sub (hh t)
      rwa [sub_self] at h
  have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) 1 0
  have hturn : turn (p.1 + 1) = turn (p.1 + 0) := turn_eq_turn.mpr ⟨1, by simp⟩
  simp only [hturn] at this
  simpa [Prod.mk_zero_zero] using this

/-- Integer multiples of the meridian. -/
theorem primitive_add_int_meridian (hR : RotationSymmetry D B a c)
    (hVD : range (solidMap Ψ) ⊆ D) {U : P → ℝ}
    (hU : ∀ p, HasFDerivAt U (betaT B (torusParam Ψ) p) p) (p : P) (m : ℤ) :
    U (p + ((m : ℝ), 0)) = U p := by
  induction m using Int.induction_on with
  | zero => simp [Prod.mk_zero_zero]
  | succ m ih =>
    have e : p + ((((m : ℤ) + 1 : ℤ) : ℝ), (0 : ℝ)) = (p + (((m : ℤ) : ℝ), 0)) + (1, 0) :=
      Prod.ext (by push_cast; simp only [Prod.fst_add]; ring) (by simp)
    rw [e, hΨ.primitive_add_meridian hR hVD hU, ih]
  | pred m ih =>
    have e : p + (((-(m : ℤ) - 1 : ℤ) : ℝ), (0 : ℝ)) + (1, 0) = p + (((-(m : ℤ) : ℤ) : ℝ), 0) :=
      Prod.ext (by push_cast; simp only [Prod.fst_add]; ring) (by simp)
    have := hΨ.primitive_add_meridian hR hVD hU (p + (((-(m : ℤ) - 1 : ℤ) : ℝ), 0))
    rw [e] at this
    rw [← this, ih]

end SolidTorusMap

end PlasmaLean.Fields.MagTorus
