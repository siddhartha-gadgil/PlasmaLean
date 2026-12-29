/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftDistance

/-! # The inner interface moves in physical space on the whole pulse -/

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

namespace Drift

variable {φ : Space → ℝ} {c : Space} {P : ℝ → Space ≃ₜ Space} {T : ℝ}

include u

/-- The Hausdorff speed of the physical inner sheet and of its enclosed
region equals the launch speed. The outer sheet is fixed pointwise. -/
theorem motion (d : Cut φ (core v.R v.z) (core v.S v.w))
    (h : Slice φ c P t) (g : Slice φ c P s) :
    hausdorffDist (P t '' range (torusMap v.R v.z)) (P s '' range (torusMap v.R v.z)) =
        |t-s| * ‖c‖ ∧
    hausdorffDist (P t '' core v.R v.z) (P s '' core v.R v.z) = |t-s| * ‖c‖ ∧
    EqOn (P t) id (range (torusMap v.S v.w)) := by
  have f := Faces.first u
  have a : range (torusMap v.R v.z) ⊆ closure (core v.R v.z) :=
    f.subset.trans frontier_subset_closure
  have k := v.dom.ci.of_isClosed_subset (f.symm ▸ isClosed_frontier) a
  refine ⟨h.distance g d k (range_nonempty _) a,?_,fun _ hx =>
    h.still d (fun m => pathComponentIn_subset m hx)⟩
  rw [← hausdorffDist_closure,← (P t).image_closure,← (P s).image_closure]
  exact h.distance g d v.dom.ci ⟨_,subset_closure u.pressure.2.1⟩ Subset.rfl

theorem distinct (d : Cut φ (core v.R v.z) (core v.S v.w))
    (h : Slice φ c P t) (g : Slice φ c P s) (n : c ≠ 0) (e : t ≠ s) :
    P t '' range (torusMap v.R v.z) ≠ P s '' range (torusMap v.R v.z) ∧
    P t '' core v.R v.z ≠ P s '' core v.R v.z := by
  obtain ⟨a,b,_⟩ := motion u d h g
  have q := mul_pos (abs_pos.mpr (sub_ne_zero.mpr e)) (norm_pos_iff.mpr n)
  constructor
  · intro w
    rw [w,hausdorffDist_self_zero] at a
    exact q.ne a
  intro w
  rw [w,hausdorffDist_self_zero] at b
  exact q.ne b

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
