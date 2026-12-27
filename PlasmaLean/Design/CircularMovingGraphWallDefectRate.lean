/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallWeight
public import PlasmaLean.Design.CircularMovingGraphFluxPull
public import PlasmaLean.Design.CircularMovingGraphDiffeo
public import PlasmaLean.Design.CircularWallPushField
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! # Second-order vacuum defect on the displaced shell -/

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


namespace WallVacuum

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X →ₗ[ℝ] (Space → Space)) {L : Set Space} (t : X)
    {B H : Space → Space} {D Ω P : Set Space}

def move (x : X) (y : Space) := y + F x y

private theorem motion_smooth (sm : ContDiff ℝ 2 (fun p : X × Space => F p.1 p.2)) :
    ContDiff ℝ 1 (Function.uncurry (move F)) :=
  contDiff_snd.add (sm.of_le (by norm_num))

private theorem smooth_det : ContDiff ℝ 1 (fun A : Space →L[ℝ] Space => A.det) := by
  have e (A : Space →L[ℝ] Space) : A.det =
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis A.toLinearMap).det :=
    (LinearMap.det_toMatrix _ _).symm
  have c (i j : Fin 3) : ContDiff ℝ 1
      (fun A : Space →L[ℝ] Space => A (EuclideanSpace.single j 1) i) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp
      (contDiff_id.clm_apply contDiff_const)
  simp_rw [e,Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply]
  fun_prop

private theorem triple (A : Space →L[ℝ] Space) :
    A.det = ⟪cross (A (Vacuum.coordVec 0)) (A (Vacuum.coordVec 1)),A (Vacuum.coordVec 2)⟫ := by
  change LinearMap.det A.toLinearMap = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply,Vacuum.coordVec,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  ring

private theorem det_rate {J : ℝ → Space →L[ℝ] Space} {M : Space →L[ℝ] Space}
    (h : HasDerivAt J M 0) (e : J 0 = ContinuousLinearMap.id ℝ Space) :
    HasDerivAt (fun r => (J r).det) (divOp M) 0 := by
  have c (i : Fin 3) : HasDerivAt (fun s => J s (Vacuum.coordVec i)) (M (Vacuum.coordVec i)) 0 :=
    by simpa using h.clm_apply (hasDerivAt_const _ (Vacuum.coordVec i))
  have d := ((crossBilinear.hasFDerivAt.comp_hasDerivAt 0 (c 0)).clm_apply (c 1)).inner ℝ (c 2)
  have a : HasDerivAt (fun r => (J r).det) (divOp M) 0 := by
    simp_rw [triple]
    convert d using 1
    · rfl
    simp [e,divOp,Vacuum.coordVec,crossBilinear_apply,cross,crossProduct,
      PiLp.inner_apply,Fin.sum_univ_three]
    ring
  exact a

theorem flux_rate (sm : ContDiff ℝ 2 (fun p : X × Space => F p.1 p.2))
    {x : Space} (db : DifferentiableAt ℝ B x) (div : fieldDiv B x = 0) :
    HasDerivAt (fun r : ℝ => fluxPull (move F (r • t)) B x) (-frozen (F t) B x) 0 := by
  let J := fun r : ℝ => jac F (r • t) x
  have e : J 0 = ContinuousLinearMap.id ℝ Space := by simp [J,jac_zero]
  have cx : ContDiff ℝ 2 (F t) := sm.comp (contDiff_const.prodMk contDiff_id)
  have d := cx.differentiable (by norm_num) x
  have h : HasDerivAt J (fderiv ℝ (F t) x) 0 := by
    have eq : J = fun r : ℝ => ContinuousLinearMap.id ℝ Space + r • fderiv ℝ (F t) x := by
      funext r
      unfold J jac
      rw [map_smul]
      change fderiv ℝ (id + r • F t) x = _
      rw [fderiv_add differentiableAt_id (d.const_smul r),fderiv_id,fderiv_const_smul d]
    rw [eq]
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (fderiv ℝ (F t) x)).const_add
      (ContinuousLinearMap.id ℝ Space)

  have i : (J 0).IsInvertible := by rw [e]; exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have m : HasDerivAt (fun r : ℝ => move F (r • t) x) (F t x) 0 := by
    simpa [move] using ((hasDerivAt_id' (0:ℝ)).smul_const (F t x)).const_add x
  have f := (det_rate h e).smul (h.clm_inverse_apply_of_completeSpace i
    ((show HasFDerivAt B (fderiv ℝ B x) (move F ((0:ℝ) • t) x) by
      simpa [move] using db.hasFDerivAt).comp_hasDerivAt 0 m))
  have sign : fieldCurl (fun y => cross (B y) (F t y)) x = -frozen (F t) B x := by
    have eq : (fun y => cross (B y) (F t y)) = -fun y => cross (F t y) (B y) := by
      funext y
      ext k
      fin_cases k <;> simp [cross,crossProduct] <;> ring
    rw [eq,fieldCurl,fderiv_neg,frozen,fieldCurl,Forms.curlOp_eq_curl,Forms.curlOp_eq_curl]
    exact map_neg curlCLM _
  rw [← sign,← transport_curl db d div]
  convert f using 1
  · rfl
  have det : (ContinuousLinearMap.id ℝ Space).det = 1 := LinearMap.det_id
  simp [e,det,move,fieldDiv]
  abel

theorem pull_smooth (cp : IsCompact L) (fix : ∀ t x, x ∉ L → F t x = 0)
    (sm : ContDiff ℝ 2 (fun p : X × Space => F p.1 p.2))
    (cb : ContDiff ℝ 1 B) (kb : HasCompactSupport B) :
    ∃ A : X → BoundedContinuousFunction Space Space, ContDiffAt ℝ 1 A 0 ∧
      ∀ᶠ u in 𝓝 (0:X), ∀ x, A u x = fluxPull (move F u) B x := by
  apply sup_regular (fun u => fluxPull (move F u) B) (cp.union kb.isCompact) (a := 0)
  · intro u x hx
    have e : move F u x = x := by simp [move,fix _ _ (fun h => hx (Or.inl h))]
    rw [fluxPull,e,image_eq_zero_of_notMem_tsupport (fun h => hx (Or.inr h)),map_zero,smul_zero]
  filter_upwards [graph_orientation F cp sm fix] with u hu x
  have c := (jac_smooth F sm).contDiffAt (x := (u,x))
  have inv := ((hu x).1.contDiffAt_map_inverse (n := 1)).comp (u,x) c
  exact (smooth_det.contDiffAt.comp (u,x) c).smul
    (inv.clm_apply (cb.comp (motion_smooth F sm)).contDiffAt)

theorem pull_l2 (cp : IsCompact L) (fix : ∀ t x, x ∉ L → F t x = 0)
    (sm : ContDiff ℝ 2 (fun p : X × Space => F p.1 p.2))
    (cd : IsCompact (closure D)) (md : MeasurableSet D)
    (cb : ContDiff ℝ 1 B) (kb : HasCompactSupport B) (div : ∀ x ∈ D, fieldDiv B x = 0)
    (q : MemLp (frozen (F t) B) 2 (volume.restrict D)) :
    ∃ p : ℝ → ShellL2 D, HasDerivAt p (-q.toLp _) 0 ∧
      ∀ᶠ r in 𝓝 (0:ℝ), ⇑(p r) =ᵐ[volume.restrict D] fluxPull (move F (r • t)) B := by
  have : IsFiniteMeasure (volume.restrict D) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) cd.measure_lt_top
  obtain ⟨A,c,e⟩ := pull_smooth F cp fix sm cb kb
  let J : BoundedContinuousFunction Space Space →L[ℝ] ShellL2 D :=
    BoundedContinuousFunction.toLp 2 (volume.restrict D) ℝ
  have ja (f) : ⇑(J f) =ᵐ[volume.restrict D] ⇑f :=
    BoundedContinuousFunction.coeFn_toLp _ _ _ f
  have path : HasDerivAt (fun r : ℝ => r • t) t 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const t
  have lim : Tendsto (fun r : ℝ => r • t) (𝓝 0) (𝓝 (0:X)) := by
    simpa using path.continuousAt.tendsto
  have d : HasDerivAt (fun r : ℝ => A (r • t)) (fderiv ℝ A 0 t) 0 := by
    have a : HasFDerivAt A (fderiv ℝ A 0) ((0:ℝ) • t) := by
      rw [zero_smul]
      exact (c.differentiableAt one_ne_zero).hasFDerivAt
    exact a.comp_hasDerivAt 0 path
  refine ⟨fun r => J (A (r • t)),?_,?_⟩
  · have eq : J (fderiv ℝ A 0 t) = -q.toLp _ := by
      apply Lp.ext
      filter_upwards [ja _,Lp.coeFn_neg (q.toLp _),q.coeFn_toLp,ae_restrict_mem md]
        with x a b h hx
      rw [a,b,Pi.neg_apply,h]
      let ev : BoundedContinuousFunction Space Space →L[ℝ] Space :=
        BoundedContinuousFunction.evalCLM ℝ x
      apply (ev.hasFDerivAt.comp_hasDerivAt 0 d).unique
      apply (flux_rate F t sm (cb.differentiable one_ne_zero x) (div x hx)).congr_of_eventuallyEq
      filter_upwards [lim.eventually e] with r hr using hr x
    rw [← eq]
    exact J.hasFDerivAt.comp_hasDerivAt 0 d
  filter_upwards [lim.eventually e] with r hr
  exact (ja _).trans (Eventually.of_forall hr)

end WallVacuum

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
