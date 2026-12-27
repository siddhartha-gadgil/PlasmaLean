/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedIdentity
public import PlasmaLean.Design.CircularMovingGraphRelColumnModulusProduct

/-! # Simultaneous rotations of the two-point product kernel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped RealInnerProductSpace ContDiff
open AngleTest Rel.Kernel

theorem tangent_sub (i : Fin 3) (x y : Y) :
    tangent i (x-y) = tangent i x - tangent i y := by
  apply Prod.ext
  · simp [tangent]
  ext j
  fin_cases i <;> fin_cases j <;> simp [tangent,axisVelocity] <;> ring

theorem paired_translate (i : Fin 3) {F : Y → ℝ} (c : Differentiable ℝ F)
    (x : Y × Y) :
    pairedRotation i (fun y => F (y.2-y.1)) x = rotation i F (x.2-x.1) := by
  unfold pairedRotation rotation
  erw [((c (x.2-x.1)).hasFDerivAt.comp x
    ((hasFDerivAt_snd ..).sub (hasFDerivAt_fst ..))).fderiv,tangent_sub]
  rfl

def SpinFixed (F : Y × Y → ℝ) : Prop :=
  ContDiff ℝ ∞ F ∧ ∀ i x, pairedRotation i F x = 0

variable {F G : Y × Y → ℝ} {f : Y → ℝ}

theorem SpinFixed.mul (c : SpinFixed F) (d : SpinFixed G) :
    SpinFixed (fun y => F y * G y) := by
  refine ⟨c.1.mul d.1,fun i x => ?_⟩
  rw [paired_mul i (c.1.differentiable (by simp)) (d.1.differentiable (by simp)),c.2,d.2]
  simp

theorem SpinFree.fst (r : SpinFree f) (c : ContDiff ℝ ∞ f) :
    SpinFixed (fun x => f x.1) :=
  ⟨c.comp contDiff_fst,fun i x =>
    (paired_fst i (c.differentiable (by simp)) x).trans (r.zero (c.of_le (by simp)) _ _)⟩

theorem SpinFree.snd (r : SpinFree f) (c : ContDiff ℝ ∞ f) :
    SpinFixed (fun x => f x.2) :=
  ⟨c.comp contDiff_snd,fun i x =>
    (paired_snd i (c.differentiable (by simp)) x).trans (r.zero (c.of_le (by simp)) _ _)⟩

theorem SpinFree.difference (r : SpinFree f) (c : ContDiff ℝ ∞ f) :
    SpinFixed (fun x => f (x.2-x.1)) :=
  ⟨c.comp (contDiff_snd.sub contDiff_fst),fun i x =>
    (paired_translate i (c.differentiable (by simp)) x).trans (r.zero (c.of_le (by simp)) _ _)⟩

theorem rectangle_radial (δ η : ℝ) : SpinFree (rectangle δ η) :=
  fun _ _ _ h => congrArg (_ * ·) (bump_radial η h)

theorem rectangle_fixed (δ η : ℝ) : SpinFixed (fun x => rectangle δ η (x.2-x.1)) :=
  (rectangle_radial δ η).difference (rectangle_smooth δ η)

theorem SpinFixed.pass (c : SpinFixed F) (d : ContDiff ℝ ∞ G) (i : Fin 3) :
    pairedRotation i (fun x => F x * G x) = fun x => F x * pairedRotation i G x := by
  funext x
  rw [paired_mul i (c.1.differentiable (by simp)) (d.differentiable (by simp)),c.2,zero_mul,zero_add]

theorem SpinFixed.pass_twice (c : SpinFixed F) (d : ContDiff ℝ ∞ G) (x : Y × Y) :
    pairedAngular (fun x => F x * G x) x = F x * pairedAngular G x := by
  rw [pairedAngular,pairedAngular,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [c.pass d,c.pass (pairedRotation_smooth d i)]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
