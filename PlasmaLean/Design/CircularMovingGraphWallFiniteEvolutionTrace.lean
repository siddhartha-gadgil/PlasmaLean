/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionTraceJoin

/-! # Normal-velocity matching follows from the material image equations -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths}


include u

theorem MotionOn.face_images (h : MotionOn v W m I) (ht : t ∈ I) :
    m.inner t '' range (torusMap v.R v.z) = m.gap t '' range (torusMap v.R v.z) ∧
    m.shell t '' range (torusMap v.R v.z) = m.gap t '' range (torusMap v.R v.z) ∧
    m.shell t '' range (torusMap v.S v.w) = m.gap t '' range (torusMap v.S v.w) := by
  rw [Faces.first u,Faces.last u]
  refine ⟨?_,Faces.shell v.dom.oi v.dom.oo (Faces.nested u) (h.shellImage t ht)⟩
  rw [(m.inner t).image_frontier,(m.gap t).image_frontier,h.coreImage t ht]

/-- Independent material velocities satisfy the normal matching conditions
solely by preservation of the two moving cell images. At the inside interface
both velocities are compared with the same moving-chart velocity. -/
theorem MotionOn.kinematic (h : MotionOn v W m I) (ht : t ∈ I)
    (d : UniqueDiffWithinAt ℝ I t) : Kinematic v m t := by
  have k (s : ℝ) (hs : s ∈ I) := MotionOn.face_images u h hs
  simp only [← u.first,← u.last] at k
  unfold Kinematic
  rw [← u.first,← u.last]
  have j := Gap.positive (h.chart t ht)
  exact ⟨(Faces.joined u.reg u.ref.oi ht d h.gap h.inner (fun x _ => j x)
    (fun s hs => (k s hs).1)).sub
      (Faces.joined u.reg u.ref.oi ht d h.gap h.shell (fun x _ => j x)
        (fun s hs => (k s hs).2.1)),
    Faces.joined u.reg u.ref.oo ht d h.gap h.shell (fun x _ => j x)
      (fun s hs => (k s hs).2.2)⟩

/-- The three actual velocities are admissible virtual velocities. -/
theorem MotionOn.velocity_test (h : MotionOn v W m I) (ht : t ∈ I)
    (d : UniqueDiffWithinAt ℝ I t) :
    Test v W m t (spatialVelocity m.inner t) (spatialVelocity m.shell t)
      (spatialVelocity m.gap t) :=
  h.admissible ht d (MotionOn.kinematic u h ht d)

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
