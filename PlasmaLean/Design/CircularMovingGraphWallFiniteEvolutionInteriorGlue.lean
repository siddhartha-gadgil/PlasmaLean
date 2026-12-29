/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorCells

/-! # From interior momentum to the complete free-interface equations -/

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



namespace Interior

variable {P Q : ℝ → Space ≃ₜ Space}
    (a : Cell (core v.R v.z) v.F P μ p ρ γ I)
    (b' : Cell (core v.S v.w \ core v.R v.z) v.G Q μ q σ γ I)

include a b'

theorem motion (W : Set Space) : MotionOn v W (coupled P Q) I := by
  have r := Rest.motion v W I
  exact ⟨a.regular,b'.regular,r.gap,fun _ ht => a.oriented ht,fun _ ht => b'.oriented ht,
    r.chart,fun _ ht => (a.image ht).trans (image_id _).symm,
    fun _ ht => (b'.image ht).trans (image_id _).symm⟩

theorem launch : Launch (coupled P Q) := ⟨a.launch,b'.launch,rfl⟩

theorem test {X Z L : Space → Space} (ht : t ∈ I)
    (w : Test v W (coupled P Q) t X Z L) : Test v W rest t X Z L := by
  refine ⟨?_,?_,w.gap,w.firstTrace,w.lastTrace,w.wall⟩
  · have e := w.inner
    simp only [coupled,a.image ht] at e
    simpa only [rest,Homeomorph.refl_apply,image_id] using e
  have e := w.shell
  simp only [coupled,b'.image ht] at e
  simpa only [rest,Homeomorph.refl_apply,image_id] using e

include u

/-- The moving plasma contributes the same boundary work as the launch.
In particular the two tests can still have independent tangential traces. -/
theorem momentum (d : UniqueDiffOn ℝ I) (ht : t ∈ I) :
    Momentum v W μ p q ρ σ γ (coupled P Q) t (H+v.correction.Y) := by
  intro X Z L w
  have z := test a b' ht w
  have eq := Rest.momentum u ρ σ γ t X Z L z
  have x := z.inner
  have y := z.shell
  rw [show rest.shell = rest.inner from rfl,Rest.work,Rest.work] at eq
  simp only [rest,Homeomorph.refl_apply,image_id] at x y eq
  simp only [coupled]
  rw [a.work ht d (inner_side v) x,b'.work ht d (middle_side u) y]
  simpa only [rest,Homeomorph.refl_apply,image_id] using eq

theorem equations (d : UniqueDiffOn ℝ I) (ht : t ∈ I) :
    Equations v H W μ p q ρ σ γ (coupled P Q) t :=
  ⟨H+v.correction.Y,Rest.vacuum u,momentum u a b' d ht⟩

theorem solution (d : UniqueDiffOn ℝ I) (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ) :
    Solution v H W μ p q ρ σ γ (coupled P Q) I :=
  ⟨motion a b' W,launch a b',pr,ps,pg,fun _ ht => equations u a b' d ht⟩

omit b' in
/-- The second material cell as well as the vacuum may stay at rest. -/
theorem core_solution (d : UniqueDiffOn ℝ I) (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ) :
    Solution v H W μ p q ρ σ γ (coupled P rest.shell) I :=
  solution u a (Cell.resting _ _ _ _ _ _ _) d pr ps pg

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
