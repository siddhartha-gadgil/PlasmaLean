/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetPlaneLoss
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetPlaneSupport

/-! # Gas support and compactness for a bounded open region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

namespace Onset

open InnerProductSpace

variable {w : ℝ} {x z e : Space} {O : Set Space}

namespace Plane
open Asymptotics

variable {κ : Space → ℝ} {A : Space → Space} {H : ℝ → ℝ} {C η δ : ℝ}

variable {P Q j : Space → Space} {D a : ℝ} {h g : ℝ → ℝ}


theorem gas (p : 0 < w) (o : IsOpen O) (b : Bornology.IsBounded O) :
    ContDiff ℝ 1 (fraction w O) ∧ (∀ x, 0 ≤ fraction w O x) ∧
    HasCompactSupport (fraction w O) := by
  have : IsFiniteMeasure (volume.restrict O) := ⟨by simpa using (b.measure_lt_top (μ:=volume))⟩
  refine ⟨(smooth_mass (μ:=volume.restrict O) p).of_le (by simp),?_,?_⟩
  · exact fun _ => integral_nonneg (fun _ => Mollifier.nonneg p _)
  apply hasCompactSupport_of_vanish (b.isCompact_closure.cthickening (r:=w))
  intro y hy
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem o.measurableSet] with z hz
  exact Mollifier.zero p (le_of_not_gt fun t => hy (thickening_subset_cthickening w (closure O)
    (mem_thickening_iff.mpr ⟨z,subset_closure hz,by rwa [dist_eq_norm]⟩)))

theorem cap (p : 0 < w) (o : IsOpen O) (n : O.Nonempty) (b : Bornology.IsBounded O)
    (u : ‖e‖ = 1) (v : Weights h g η) (C : ℝ) (r : 0 < a) (d : 0 < δ) :
    ∃ D, (∃ x, 0 < level e D x ∧ 0 < fraction w O x) ∧
      ∀ x, 0 ≤ level e D x → fraction w O x < η ∧ fraction w O x < δ ∧
        (0 < fraction w O x → loss h g C a (fraction w O x) < a/2) ∧
        ‖fderiv ℝ (fraction w O) x‖ ≤ -2 * (fderiv ℝ (fraction w O) x e) := by
  obtain ⟨t,j,s⟩ := loss_small v C r
  obtain ⟨D,⟨x,f,i⟩,g⟩ := support_plane w p O o n b _ (lt_min v.pos (lt_min d j)) e u
  refine ⟨D,⟨x,sub_pos.mpr f,i⟩,?_⟩
  intro y l
  obtain ⟨t,m⟩ := g y (sub_nonneg.mp l)
  obtain ⟨v,r⟩ := lt_min_iff.mp t
  obtain ⟨d,q⟩ := lt_min_iff.mp r
  exact ⟨v,d,fun j => s _ ⟨j,q⟩,m⟩

end Plane

end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
