/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchBulk

/-! # The moving inverse at the initial time and the drift in labels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


variable {Q : ℝ → Space ≃ₜ Space}

theorem first_F (z : R 0 = Homeomorph.refl _) (x : Space) :
    Material.F R 0 x = ContinuousLinearMap.id ℝ Space := by
  rw [Material.F,z]; exact fderiv_id

theorem first_J (z : R 0 = Homeomorph.refl _) (x : Space) :
    Material.J R 0 x = 1 := by
  rw [Material.J,first_F z]
  exact LinearMap.det_id

/-- At launch an explicit triangular inverse suffices. The material
chart need not be regular away from the physical shell at later times. -/
theorem first_inverse (c : Regular Q) (z : Q 0 = Homeomorph.refl _) (x : Space) :
    ContDiffAt ℝ 2 (fun p : ℝ × Space => (Q p.1).symm p.2) (0,x) := by
  let Y := fun p : ℝ × Space => Q p.1 p.2
  let A := fderiv ℝ Y (0,x)
  let L := (ContinuousLinearMap.fst ℝ ℝ Space).prod A
  have b (w : Space) : A (0,w) = w := by
    rw [show A (0,w) = _ from Relative.vertical c 0 x w,first_F z]
    rfl
  have h : Function.Bijective L.toLinearMap := by
    unfold Function.Bijective
    rw [← LinearMap.injective_iff_surjective,and_self_iff,← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨t,y⟩ e
    change (t,A (t,y)) = (0,0) at e
    obtain ⟨rfl,i⟩ := Prod.mk.inj e
    rw [b] at i
    rw [i]
    rfl
  let G := (LinearEquiv.ofBijective L.toLinearMap h).toContinuousLinearEquiv
  let f := fun p : ℝ × Space => (p.1,Y p)
  have r : ContDiffAt ℝ 2 f (0,x) := (contDiff_fst.prodMk c).contDiffAt
  have d : HasFDerivAt f (G : _ →L[ℝ] _) (0,x) :=
    hasFDerivAt_fst.prodMk (c.differentiable (by norm_num) _).hasFDerivAt
  have i : f (0,x) = (0,x) := by simp [f,Y,z]
  have j := (r.to_localInverse d (by norm_num)).snd
  rw [i] at j
  refine j.congr_of_eventuallyEq ?_
  have e := (r.hasStrictFDerivAt d (by norm_num)).eventually_right_inverse
  rw [i] at e
  filter_upwards [e] with p hp
  exact (congrArg (fun z : ℝ × Space => (Q z.1).symm z.2) hp.symm).trans
    ((Q _).symm_apply_apply _)

def label (Q R : ℝ → Space ≃ₜ Space) (s : ℝ) (x : Space) := (Q s).symm (R s x)

theorem label_rate (a : Regular Q) (c : Regular R) (l : Q 0 = Homeomorph.refl _)
    (z : R 0 = Homeomorph.refl _) (x : Space) :
    HasDerivAt (fun s => label Q R s x) (Material.velocity R 0 x - Material.velocity Q 0 x) 0 := by
  have e : Relative.label Q R x 0 = x := by simp [Relative.label,l,z]
  have i : 0 < Material.J Q 0 (Relative.label Q R x 0) := by rw [first_J l]; exact zero_lt_one
  have b := Relative.rate a c i
  rw [first_F l,ContinuousLinearMap.id_apply,spatialVelocity,Function.comp_apply,
    Homeomorph.symm_apply_apply,spatialVelocity,Function.comp_apply] at b
  change deriv (Relative.label Q R x) 0 = _ - Material.velocity Q 0 (Relative.label Q R x 0) at b
  rw [e] at b
  rw [← b]
  exact (Relative.regular a c i).hasDerivAt

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
