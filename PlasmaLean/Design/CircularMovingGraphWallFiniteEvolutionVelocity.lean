/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionData

/-! # Velocity tests at the three moving cells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths}

theorem velocity_test {R : ℝ → Space ≃ₜ Space} (h : Regular R) (j : Oriented R t D) :
    TestOn (R t '' D) (spatialVelocity R t) := by
  have v : ContDiff ℝ 1 (velocity R t) :=
    (smooth_velocity h).comp (contDiff_const.prodMk contDiff_id)
  exact virtual_regular h j (fun _ _ => v.contDiffAt)

theorem MotionOn.wall (h : MotionOn v W m I) (ht : t ∈ I) (d : UniqueDiffWithinAt ℝ I t) :
    EqOn (spatialVelocity m.gap t) 0 Wᶜ := by
  intro x hx
  have a (s) (hs : s ∈ I) : m.gap s x = x := (h.chart _ hs).fixed hx
  have e : (m.gap t).symm x = x := (m.gap t).symm_apply_eq.mpr (a t ht).symm
  have z : HasDerivWithinAt (fun s => m.gap s x) 0 I t :=
    (hasDerivWithinAt_const t I x).congr a (a t ht)
  rw [spatialVelocity,Function.comp_apply,e,Pi.zero_apply]
  exact ((rate_R h.gap t x).hasDerivWithinAt.derivWithin d).symm.trans (z.derivWithin d)

def Kinematic (v : TraceVacuum l j A M G F) (m : Paths) (t : ℝ) :=
  Joined (torusMap v.R v.z) (m.gap t) (spatialVelocity m.inner t) (spatialVelocity m.shell t) ∧
  Joined (torusMap v.S v.w) (m.gap t) (spatialVelocity m.shell t) (spatialVelocity m.gap t)

theorem MotionOn.admissible (h : MotionOn v W m I) (ht : t ∈ I)
    (d : UniqueDiffWithinAt ℝ I t) (join : Kinematic v m t) :
    Test v W m t (spatialVelocity m.inner t) (spatialVelocity m.shell t)
      (spatialVelocity m.gap t) :=
  ⟨velocity_test h.inner (h.corePos t ht),velocity_test h.shell (h.shellPos t ht),
    velocity_test h.gap (fun x _ => Gap.positive (h.chart t ht) x),join.1,join.2,h.wall ht d⟩

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
