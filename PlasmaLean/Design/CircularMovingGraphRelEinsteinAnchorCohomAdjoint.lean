/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorCohomJacobian

/-! # A single adjoint solve for the angular frequency functional -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
namespace Anchor

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped RealInnerProductSpace Interval

namespace Predictor

variable {s A L F Z b γ σ : ℝ} {f Q u w : Newton.Angular}

theorem adjoint (hu : StripFunction s F u) (hw : StripFunction s Z w)
    (ps : 0 < s) (cf : ctrace f) (cq : ctrace Q)
    (eu : ∀ x y : ℝ, dx u (x,y)*b + dt u (x,y) = -f (x,y) + mean f)
    (ew : ∀ x y : ℝ, dx w (x,y)*b + dt w (x,y) = -Q (x,y) + mean Q) :
    mean (fun z => Q z * dx u z) = mean (fun z => f z * dx w z) := by
  have pu := periodic hu ps
  have pw := periodic hw ps
  have cu : ctrace (dx u) := pu.derivative (1,0)
  have cw : ctrace (dx w) := pw.derivative (1,0)
  have ct : ctrace (dt u) := pu.derivative (0,1)
  have cv : ctrace (dt w) := pw.derivative (0,1)
  rw [← sub_eq_zero,← sub_mean (f := fun z => Q z * dx u z) (g := fun z => f z * dx w z)
    (cq.mul cu) (cf.mul cw)]
  let D := fun z => dx w z * dt u z - dt w z * dx u z
  let C := fun z => mean Q * dx u z - mean f * dx w z
  have cd : ctrace D := (cw.mul ct).sub (cv.mul cu)
  have cc : ctrace C := (continuous_const.mul cu).sub (continuous_const.mul cw)
  refine (congr_mean (g := fun z => D z + C z) ?_).trans ?_
  · intro x y
    unfold C D
    linear_combination -(dx w (x,y)) * eu x y + (dx u (x,y)) * ew x y
  rw [mean_add (f := D) (g := C) cd cc,show mean D = 0 from determinant hw hu ps,zero_add]
  unfold C
  rw [sub_mean (f := fun z => mean Q * dx u z) (g := fun z => mean f * dx w z)
    (continuous_const.mul cu) (continuous_const.mul cw),mean_mul,mean_mul,pu.mx,pw.mx]
  ring

def Data.weighted (d : Data) (b : ℝ) (Z : Newton.Angular) : Newton.Angular :=
  fun z => d.speed b z + d.energy z * dx Z z

namespace Loss
variable (loss : Loss b γ σ) {d : Data} (h : d.OnStrip b s A)
    (twist : StripFunction s L Q) (room : σ < s)

include loss h twist room

/-- Secants of the mean predictor need only a single corrector computed at
the chosen anchor. No angular derivative of the varying data is required. -/
theorem predicted :
    d.predicted b Q = b + (mean (d.weighted b (solve b Q))).re := by
  have v := loss.correction h.h room
  have w' := loss.correction twist room
  have k := sub_pos.mpr room
  have l := loss.step.trans room
  have eq := adjoint (b := b) v.1 w'.1 k (h.h.trace l) (twist.trace l)
    (fun x y => (v.2.2 (x,y) (by simp [Newton.strip,k])).1)
    (fun x y => (w'.2.2 (x,y) (by simp [Newton.strip,k])).1)
  have cu : ctrace (dx (solve b d.energy)) := (periodic v.1 k).derivative (1,0)
  have cw : ctrace (dx (solve b Q)) := (periodic w'.1 k).derivative (1,0)
  unfold Data.predicted Data.drive Data.weighted Data.P
  rw [mean_add (h.v.trace l) ((twist.trace l).mul cu),
    mean_add (h.v.trace l) ((h.h.trace l).mul cw),eq]

end Loss

end Predictor


end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
