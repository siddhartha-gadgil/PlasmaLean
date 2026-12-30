/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetPlaneRow

/-! # Smoothness of the corrected stress and vanishing derivative at vacuum -/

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


theorem row_smooth (k : ContDiff ℝ 1 κ) (n : ∀ z, 0 ≤ κ z) (u : ‖e‖ = 1)
    (cp : ContDiff ℝ 1 P) (cq : ContDiff ℝ 1 Q) (v : Weights h g η)
    (p : 0 < a) (c : 0 < C) (f : κ x < η) (d : κ x < δ)
    (b : ∀ z, κ z ≤ δ → ‖P z‖ ≤ C * κ z ∧ ‖Q z‖ ≤ C * κ z) :
    ContDiffAt ℝ 1 (row a κ e P Q h g) x := by
  exact (smooth k n (adjust_smooth k cq) (add_pos c p) f d
    (fun z l => adjust_bound u p (n z) (b z l).2)
    v.hcont v.hsmooth (tiny v.pos v.hcont v.hpos v.hlim)).sub
    (smooth k n cp c f d (fun z l => (b z l).1)
      v.gcont v.gsmooth (tiny v.pos v.hcont v.hpos v.glim))

theorem div_zero (k : ContDiff ℝ 1 κ) (n : ∀ z, 0 ≤ κ z) (u : ‖e‖ = 1)
    (v : Weights h g η) (p : 0 < a) (t : κ x = 0) (d : κ x < δ)
    (b : ∀ z, κ z ≤ δ → ‖P z‖ ≤ C * κ z ∧ ‖Q z‖ ≤ C * κ z) :
    fieldDiv (row a κ e P Q h g) x = 0 := by
  have l : ∀ᶠ z in 𝓝 x, κ z < δ := k.continuous.continuousAt.eventually (gt_mem_nhds d)
  have s := flat_weighted (A:=adjust a κ e Q) k n t
    (l.mono fun y r => adjust_bound u p (n y) (b y r.le).2)
    (comp_continuous k n (t.trans_lt v.pos) v.hcont)
  have q := flat_weighted k n t (l.mono fun y r => (b y r.le).1)
    (comp_continuous k n (t.trans_lt v.pos) v.gcont)
  have r : HasFDerivAt (row a κ e P Q h g)
      ((0 : Space →L[ℝ] Space) - 0) x := s.sub q
  rw [fieldDiv,r.fderiv]
  simp [divOp]

end Plane

end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
