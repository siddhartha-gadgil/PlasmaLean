/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorCohomDiff

/-! # Fixed-period angular correction without assuming transverse differentiability -/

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

variable {b s σ γ L A : ℝ} {Q : Newton.Angular}

structure Data where
  H : Newton.Angles → ℂ → ℂ
  V : Newton.Angles → ℂ → ℂ

namespace Data
variable (d : Data)

def energy : Newton.Angular := fun z => d.H z 0
def speed (b : ℝ) : Newton.Angular := fun z => d.V z 0 - b

/-- Zero-period correction of the primitive. The linear φ term keeps
the poloidal period fixed and cancels the constant mode of the energy. -/
def delta (b : ℝ) : Newton.Angular :=
  fun z => solve b d.energy z - mean d.energy * z.2

def P (b : ℝ) := dx (solve b d.energy)

/-- Use the same reference twist Q for every secant. -/
def drive (b : ℝ) (Q : Newton.Angular) : Newton.Angular :=
  fun z => d.speed b z + Q z * d.P b z

def phase (b : ℝ) (Q : Newton.Angular) := solve b (d.drive b Q)

def predicted (b : ℝ) (Q : Newton.Angular) : ℝ := b + (mean (d.drive b Q)).re

def updatedH (b : ℝ) : Newton.Angular :=
  fun z => d.H z (d.P b z) + dt (solve b d.energy) z - mean d.energy

def updatedV (b : ℝ) (Q : Newton.Angular) : Newton.Angular :=
  fun z => (1 + dx (d.phase b Q) z) * d.V z (d.P b z) + dt (d.phase b Q) z

structure OnStrip (b s A : ℝ) : Prop where
  h : StripFunction s A d.energy
  v : StripFunction s A (d.speed b)
  rh : RealTrace d.energy
  rv : RealTrace (d.speed b)

end Data

def cost (γ σ L : ℝ) := 1 + L * constant γ σ

namespace Loss
variable (loss : Loss b γ σ) {d : Data} (h : d.OnStrip b s A)
    (twist : StripFunction s L Q) (qr : RealTrace Q) (room : 2*σ < s)
include loss h twist room

theorem drive :
    StripFunction (s-σ) (cost γ σ L*A) (d.drive b Q) := by
  have e := (h.v.restrict (sub_le_self _ loss.step.le)).plus
    ((twist.restrict (sub_le_self _ loss.step.le)).times
      (loss.first_column h.h (by linarith only [loss.step,room])))
  rwa [show cost γ σ L*A = A + L*(constant γ σ*A) by unfold cost; ring]

theorem shifted : StripFunction (s-σ-σ) (constant γ σ*(cost γ σ L*A)) (d.phase b Q) :=
  (loss.correction (loss.drive h twist room) (by linarith only [room])).1

include qr

theorem real :
    RealTrace (solve b d.energy) ∧ RealTrace (d.drive b Q) ∧
    RealTrace (d.phase b Q) ∧ (d.predicted b Q : ℂ) = b + mean (d.drive b Q) := by
  have lt : σ < s := by linarith only [loss.step,room]
  have e := loss.correction h.h lt
  have a := e.2.1 h.rh
  have re : RealTrace (d.drive b Q) := by
    intro x y
    have j := partial_real (sub_pos.mpr lt) e.1 a x y
    simp [Data.drive,Data.P,dx,Complex.mul_im,h.rv x y,qr x y,j]
  refine ⟨a,re,(loss.correction (loss.drive h twist room) (by linarith only [room])).2.1 re,?_⟩
  unfold Data.predicted
  rw [Complex.ofReal_add]
  exact congrArg (fun v => (b:ℂ) + v) (Complex.ext rfl (mean_real re).symm)

/-- Exact cancellation of both linear terms. These hold on the image
of the original coordinates. The right sides are Taylor remainders
and a product of small errors. -/
theorem residuals {z : Newton.Angles} (hz : z ∈ Newton.strip (s-σ-σ)) :
    d.updatedH b z = d.H z (d.P b z) - d.H z 0 - (b:ℂ)*d.P b z ∧
    d.updatedV b Q z - d.predicted b Q =
      d.V z (d.P b z) - d.V z 0 - Q z*d.P b z +
        dx (d.phase b Q) z * (d.V z (d.P b z) - b) := by
  have sub : Newton.strip (s-σ-σ) ⊆ Newton.strip (s-σ) :=
    fun _ h => ⟨h.1.trans_le (sub_le_self _ loss.step.le),
      h.2.trans_le (sub_le_self _ loss.step.le)⟩
  have e := ((loss.correction h.h (by linarith only [loss.step,room])).2.2 z (sub hz)).1
  have v := ((loss.correction (loss.drive h twist room) (by linarith only [room])).2.2 z hz).1
  constructor
  · unfold Data.updatedH Data.P
    rw [show d.H z 0 = d.energy z from rfl]
    linear_combination e
  rw [(loss.real h twist qr room).2.2.2]
  change dx (d.phase b Q) z*b + dt (d.phase b Q) z =
    -((d.V z 0 - b)+Q z*d.P b z) + mean (d.drive b Q) at v
  unfold Data.updatedV
  linear_combination v

end Loss

end Predictor


end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
