/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDriftJetRegularLayer

/-! # Actual fourth-order regularity on both moving open plasma cells -/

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

namespace Drift

open Hyperbolic Interior

variable {φ : Space → ℝ} {B : Space → Space} {I : Set ℝ} {D E Ω : Set Space}
    {c x : Space} {t τ L ε : ℝ} {P : ℝ → Space ≃ₜ Space}

theorem rigid_regular (r : ∀ t ∈ I, Slice φ c P t) (d : Cut φ D E) (ht : t ∈ I)
    (u : UniqueDiffWithinAt ℝ I t) (hx : x ∉ transition φ) (a : ContDiffAt ℝ 4 B x) :
    ContDiffAt ℝ 4 (MHD.physical B P t) (P t x) := by
  obtain ⟨w,_,m⟩ := rigid_patch r d hx
  have b : ContDiffAt ℝ 4 (fun y => MHD.physical B P t (y + t • w)) x :=
    (MHD.launch_regular contDiffAt_const a).congr_of_eventuallyEq
      (rigid_germ (r _ ht) d ht u m B)
  rw [m.self_of_nhds.2 _ ht]
  have f : ContDiffAt ℝ 4 (fun y => MHD.physical B P t (y + t • w)) (x + t • w - t • w) :=
    by simpa
  have j := f.comp (f := fun y => y - t • w) (x+t • w) (contDiffAt_id.sub contDiffAt_const)
  simpa [Function.comp_def] using j

/-- Spatial regularity of Eulerian density, velocity and magnetic field
on the two open cells. No derivatives through a current sheet enter
this statement. -/
structure OpenRegular (D E : Set Space) (F B : Space → Space)
    (P : ℝ → Space ≃ₜ Space) (I : Set ℝ) : Prop where
  core : ∀ t ∈ I, ∀ y ∈ P t '' D, ContDiffAt ℝ 4 (MHD.physical F P t) y
  shell : ∀ t ∈ I, ∀ y ∈ P t '' (E \ closure D), ContDiffAt ℝ 4 (MHD.physical B P t) y

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}


variable {φ : Space → ℝ} {T L τ ε : ℝ} {c : Space}
  {Z : Space → ℝ → Profile MHD.Index} {P : Space → ℝ → Space ≃ₜ Space}

include u

theorem MovingFamily.regular (d : Cut φ (core v.R v.z) (core v.S v.w))
    (h : MovingFamily v H W μ p q ρ σ γ φ L τ Z P)
    (a : c ∈ closedBall (0:Space) L)
    (z : ∀ t ∈ Icc 0 τ, ContDiff ℝ 4 (Z c t)) :
    OpenRegular (core v.R v.z) (core v.S v.w) v.F v.G (P c) (Icc 0 τ) := by
  have k := uniqueDiffOn_Icc h.positive
  have m := (h.run c a).slice
  constructor
  · rintro t ht _ ⟨x,hx,rfl⟩
    have n : x ∉ transition φ := by
      intro y
      have g : φ x = 1 := d.core (subset_closure hx)
      linarith only [g,y.2]
    exact rigid_regular m d ht (k _ ht) n
      (MHD.side_analytic v.dom.oi (inner_side v) hx).contDiffAt
  rintro t ht _ ⟨x,hx,rfl⟩
  by_cases n : x ∈ transition φ
  · have j := (m t ht).image_transition (mem_image_of_mem _ n)
    exact (z _ ht).contDiffAt.congr_of_eventuallyEq
      ((h.layer_eq a ht).eventuallyEq_of_mem (d.testing_open.mem_nhds j))
  exact rigid_regular m d ht (k _ ht) n
    (MHD.side_analytic (v.dom.oo.sdiff isClosed_closure) (shell_side u) hx).contDiffAt

end Drift

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
