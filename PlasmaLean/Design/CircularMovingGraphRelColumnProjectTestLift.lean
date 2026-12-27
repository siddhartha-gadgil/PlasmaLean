/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnProjectTestScalar

/-! # Radial lift of a compact axial test and its paired derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

def lateralPart : ℝ × Space →L[ℝ] Tangent :=
  (WithLp.fstL 2 ℝ Tangent ℝ).comp
    (Lateral.split.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ ℝ Space))

def axialPart : ℝ × Space →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ Space).prod
    ((EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Space))

def liftScalar (F : ℝ × ℝ → ℝ) (z : ℝ × Space) :=
  diskBump.normed volume (lateral z.2) * F (z.1,z.2 2)

theorem liftScalar_apply (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (v : Tangent) :
    liftScalar F (liftPoint (z,v)) = diskBump.normed volume v * F z := by
  rw [liftScalar,liftPoint,lateral_stack,stack_axis]

theorem liftScalar_cont {F : ℝ × ℝ → ℝ} (c : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (liftScalar F) :=
  ((diskBump.contDiff_normed (n:=1)).comp lateralPart.contDiff).mul (c.comp axialPart.contDiff)

theorem liftScalar_inside {F : ℝ × ℝ → ℝ} (z : ℝ × Space) (a : liftScalar F z ≠ 0) :
    ‖lateral z.2‖ ≤ 1 :=
  disk_inside (ψ:=fun y => F (z.1,y)) a

theorem liftScalar_support {F : ℝ × ℝ → ℝ} (k : HasCompactSupport F) :
    HasCompactSupport (liftScalar F) := by
  have j : Continuous (Function.uncurry stack) := Lateral.split.symm.continuous.comp
    (by fun_prop : Continuous (WithLp.toLp 2 : Tangent × ℝ → _))
  have l : Continuous liftPoint :=
    (continuous_fst.comp continuous_fst).prodMk
      (j.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  refine HasCompactSupport.intro ((k.prod (isCompact_closedBall (0:Tangent) 1)).image l) ?_
  intro z e
  by_contra n
  apply e
  exact ⟨((z.1,z.2 2),lateral z.2),⟨subset_tsupport F (show F (z.1,z.2 2) ≠ 0 from
    fun u => n (by simp [liftScalar,u])),mem_closedBall_zero_iff.mpr (liftScalar_inside z n)⟩,
    by simp [liftPoint,stack_lateral]⟩

theorem disk_odd (v y : Tangent) :
    fderiv ℝ (diskBump.normed volume) (-v) y =
      -fderiv ℝ (diskBump.normed volume) v y := by
  have a := ((diskBump.contDiff_normed (μ:=volume) (n:=1)).differentiable one_ne_zero
    (-v)).hasFDerivAt
  have b : HasFDerivAt (fun x : Tangent => -x) (-(ContinuousLinearMap.id ℝ Tangent)) v :=
    (hasFDerivAt_id v).neg
  have j := a.comp v b
  rw [show diskBump.normed volume ∘ (fun x : Tangent => -x) = diskBump.normed volume from
    funext (fun x => diskBump.normed_neg x)] at j
  rw [j.fderiv]
  simp

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
