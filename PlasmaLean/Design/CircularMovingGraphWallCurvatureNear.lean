/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallCurvatureBase

/-! # Curvature control by tangential derivatives of the physical traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Metric Persist
namespace Persist.GraphMetric
open CoilControl SmoothBoundary Frequency CurvedFace
open scoped RealInnerProductSpace


private theorem uniform {X : Type} [TopologicalSpace X] (f g : X × Plane × Plane → ℝ)
    (cf : Continuous f) (cg : Continuous g) {z₀ : X}
    (base : ∀ q ∈ angularCell, ∀ u : Plane, ‖u‖ = 1 → f (z₀,q,u) < g (z₀,q,u)) :
    ∀ᶠ z in 𝓝 z₀, ∀ q ∈ angularCell, ∀ u : Plane, ‖u‖ = 1 → f (z,q,u) < g (z,q,u) := by
  have sub : {z₀} ×ˢ (angularCell ×ˢ sphere (0:Plane) 1) ⊆ {z | f z < g z} := by
    rintro ⟨z,q,u⟩ ⟨hz,hq,hu⟩
    change z = z₀ at hz
    subst z
    exact base q hq u (mem_sphere_zero_iff_norm.mp hu)
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  obtain ⟨U,V,ou,_,su,sv,inc⟩ := generalized_tube_lemma isCompact_singleton
    (cp.prod (isCompact_sphere (0:Plane) 1)) (isOpen_lt cf cg) sub
  filter_upwards [ou.mem_nhds (su (mem_singleton _))] with z hz q hq u hu
  exact inc (show (z,q,u) ∈ U ×ˢ V from ⟨hz,sv ⟨hq,mem_sphere_zero_iff_norm.mpr hu⟩⟩)

private theorem partialContinuous {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → Map3} (c : ContDiff ℝ 1 (Function.uncurry F)) :
    Continuous (fun z : X × Plane => fderiv ℝ (F z.1) z.2) := by
  have e (x : X) (q : Plane) : fderiv ℝ (F x) q =
      (fderiv ℝ (Function.uncurry F) (x,q)).comp (ContinuousLinearMap.inr ℝ X Plane) := by
    have d := (hasFDerivAt_const (𝕜 := ℝ) x q).prodMk (hasFDerivAt_id (𝕜 := ℝ) q)
    exact ((c.differentiable one_ne_zero (x,q)).hasFDerivAt.comp q d).fderiv
  simp_rw [e]
  exact (c.continuous_fderiv one_ne_zero).clm_comp continuous_const

private theorem curvature_open {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (i : CurvedFace) {K B : X → Map3} (ck : ContDiff ℝ 1 (Function.uncurry K))
    (cb : ContDiff ℝ 1 (Function.uncurry B)) {m : ℝ} {x : X}
    (h : TraceCurvature i (K x) (B x) m) :
    ∀ᶠ z in 𝓝 x, TraceCurvature i (K z) (B z) m := by
  have c : Continuous (fun z : X × Plane × Plane => (z.1,z.2.1)) :=
    continuous_fst.prodMk continuous_snd.fst
  have d := (partialContinuous ck).comp c
  have a := d.clm_apply (continuous_const (y := ((1,0):Plane)))
  have b := d.clm_apply (continuous_const (y := ((0,1):Plane)))
  have j : Continuous (fun z : X × Plane × Plane => faceJac (K z.1) z.2.1) :=
    (((a.inner a).mul (b.inner b)).sub ((a.inner b).pow 2)).sqrt
  exact uniform _ _ (j.mul (((partialContinuous cb).comp c).norm.mul (cb.continuous.comp c).norm))
    ((continuous_const (y := m) |>.mul ((jac_cont i.toClockFace).comp continuous_snd.fst)).mul
      (d.clm_apply continuous_snd.snd).norm) h

private theorem ratio_bound {S : Set (Plane × Plane)} (cp : IsCompact S)
    {f g : Plane × Plane → ℝ} (a : Continuous f) (b : Continuous g)
    (nz : ∀ z ∈ S, 0 < g z) :
    ∃ m : ℝ, 0 < m ∧ ∀ z ∈ S, f z < m * g z := by
  obtain ⟨M,bound⟩ := cp.exists_bound_of_continuousOn
    (a.continuousOn.div b.continuousOn (fun z hz => (nz z hz).ne'))
  refine ⟨|M|+1,by positivity,?_⟩
  intro z hz
  apply (div_lt_iff₀ (nz z hz)).mp
  exact lt_of_le_of_lt ((le_abs_self _).trans (bound _ hz)) (by linarith [le_abs_self M])

private theorem curvature_base (i : CurvedFace) {B : Map3} (cb : ContDiff ℝ 1 B) :
    ∃ m : ℝ, 0 < m ∧ TraceCurvature i i.toTestFace.map B m := by
  let S := angularCell ×ˢ sphere (0:Plane) 1
  have cp : IsCompact S := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_sphere _ _)
  have nz (z : Plane × Plane) (hz : z ∈ S) : 0 < ‖fderiv ℝ i.toTestFace.map z.1 z.2‖ := by
    apply norm_pos_iff.mpr
    intro h
    have e := i.emb.immersion z.1 (h.trans (map_zero _).symm)
    have t := mem_sphere_zero_iff_norm.mp hz.2
    simp [e] at t
  have b := ((cb.continuous_fderiv one_ne_zero).norm.mul cb.continuous.norm).comp
    (continuous_fst (Y := Plane))
  have d := ((i.ak.fderiv.continuous.comp continuous_fst).clm_apply continuous_snd).norm
  obtain ⟨M,pm,bound⟩ := ratio_bound cp b d nz
  refine ⟨M,pm,?_⟩
  intro q hq u hu
  rw [mul_comm M,mul_assoc]
  exact mul_lt_mul_of_pos_left (bound (q,u) ⟨hq,mem_sphere_zero_iff_norm.mpr hu⟩)
    (jac_positive i.toClockFace q)

private theorem eval_joint : ContDiff ℝ 1 (Function.uncurry evaluated) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp
    (f := fun (x : VectorModes × Plane) j => synthesis 18 (x.1 j) x.2)
  apply contDiff_pi.mpr
  intro j
  have g : ContDiff ℝ 1 (fun x : VectorModes × Plane => (x.1 j,x.2)) :=
    (((ContinuousLinearMap.proj j : VectorModes →L[ℝ] ScalarModes).contDiff).comp contDiff_fst).prodMk contDiff_snd
  exact (synthesis_joint (s := 18) (m := 1) (by norm_num)).comp g

def wallChart (F : SurfacePair →ₗ[ℝ] (Space → Space)) (i : CurvedFace)
    (x : SurfacePair) : Map3 := fun q => i.toTestFace.map q + F x (i.toTestFace.map q)

private theorem field_smooth (l : ℝ) :
    ContDiff ℝ 1 (Function.uncurry (fun x : SurfacePair × VectorModes => l • evaluated x.2)) := by
  have z : ContDiff ℝ 1 (fun p : (SurfacePair × VectorModes) × Plane => (p.1.2,p.2)) :=
    (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
  change ContDiff ℝ 1 (fun p : (SurfacePair × VectorModes) × Plane =>
    l • (Function.uncurry evaluated) (p.1.2,p.2))
  exact (contDiff_const (c := l)).smul (eval_joint.comp z)

private theorem chart_smooth (i : CurvedFace) (F : SurfacePair →ₗ[ℝ] (Space → Space))
    (cF : ContDiff ℝ 15 (fun p : SurfacePair × Space => F p.1 p.2)) :
    ContDiff ℝ 1 (Function.uncurry (fun x : SurfacePair × VectorModes => wallChart F i x.1)) := by
  have k : ContDiff ℝ 1 (fun p : (SurfacePair × VectorModes) × Plane => i.toTestFace.map p.2) :=
    i.ak.contDiff.comp contDiff_snd
  exact k.add ((cF.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 15)).comp
      ((contDiff_fst.comp contDiff_fst).prodMk k))

theorem curvature_near (i : CurvedFace) (l : ℝ) {B : Map3} (cb : ContDiff ℝ 1 B) :
    ∃ m : ℝ, 0 < m ∧ ∀ (F : SurfacePair →ₗ[ℝ] (Space → Space)),
      ContDiff ℝ 15 (fun p : SurfacePair × Space => F p.1 p.2) →
      ∀ A : VectorModes, evaluated A = B →
      ∀ᶠ z in 𝓝 ((0,A) : SurfacePair × VectorModes),
        TraceCurvature i (wallChart F i z.1) (l • evaluated z.2) m := by
  obtain ⟨m,pm,b⟩ := curvature_base i (B := l • B) (contDiff_const.smul cb)
  refine ⟨m,pm,?_⟩
  intro F cF A e
  apply curvature_open i (chart_smooth i F cF) (field_smooth l)
  have hz : wallChart F i 0 = i.toTestFace.map := by funext q; simp [wallChart]
  change TraceCurvature i (wallChart F i 0) (l • evaluated A) m
  rwa [hz,e]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
