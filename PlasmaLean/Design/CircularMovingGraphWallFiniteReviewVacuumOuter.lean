/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteFreeIndependent

/-! # The vacuum affine class depends only on the motion of the outer sheet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace

namespace WallPath.Nonlinear.Audit
open FiniteLift WallVacuum

variable {i o : CurvedFace} {Ψ Φ χ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
    {P B V X Y Z : Space → Space} {f g : Label}

theorem supported_discrepancy (w : Chart W V Φ) (z : Chart W X χ)
    (sv : tsupport V ⊆ W) (sx : tsupport X ⊆ W) (Y : Space → Space) :
    tsupport (discrepancy Φ χ Y) ⊆ W := by
  have s : tsupport (discrepancy Φ χ Y) ⊆ tsupport V ∪ tsupport X := by
    apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
    intro x h
    by_contra no
    rw [Set.mem_union,not_or] at no
    have e : ⇑Φ =ᶠ[𝓝 x] ⇑χ := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp no.1,
        notMem_tsupport_iff_eventuallyEq.mp no.2] with y a b
      rw [w.chart,z.chart,a,b]
    apply h
    rw [discrepancy,Pi.sub_apply,covector,covector,e.fderiv_eq,e.self_of_nhds,sub_self]
  exact s.trans (union_subset sv sx)

/-- Matching the two maps on the outer plasma sheet alone gives identical vacuum
regions and identical affine subspaces, including all transported periods. -/
theorem vacuum_outer (u : WallData v H μ p q b i o U J D W Ψ C)
    (globalB : GlobalMagnetic (v.field H))
    (w : Chart W V Φ) (z : Chart W X χ)
    (sv : tsupport V ⊆ W) (sx : tsupport X ⊆ W)
    (eo : EqOn Φ χ (range (torusMap v.S v.w))) :
    FreeGap (W \ core v.S v.w) (H+v.correction.Y) Φ χ := by
  have ne : (core v.R v.z).Nonempty := ⟨_,u.pressure.2.1⟩
  have sub : core v.R v.z ⊆ core v.S v.w := subset_closure.trans v.nested
  have oc := image_core v.dom.outer v.dom.co (ne.mono sub) eo
  have ig : Φ '' (W \ core v.S v.w) = χ '' (W \ core v.S v.w) := by
    rw [gap_image w,gap_image z,oc]
  have c (Y : Space → Space) (cy : ContDiff ℝ 1 Y) : ContDiff ℝ 1 (discrepancy Φ χ Y) :=
    (pull_smooth w.smooth cy).sub (pull_smooth z.smooth cy)
  have b' (Y) (d : ContDiff ℝ 1 Y) :=
    null_core u.reg u.ref.oo (u.ref.nest (subset_closure u.axis)) u.ref.dom.co
      u.last u.outer w.smooth z.smooth eo (c Y d)
  have gb (Y) (d : ContDiff ℝ 1 Y) :=
    (BoundaryNull.wall (c Y d) (supported_discrepancy w z sv sx Y)).diff (b' Y d) (c Y d)
      u.wall.cp v.dom.oo.measurableSet (subset_closure.trans u.gap)
  refine free_gap w z (outer_side u) globalB ?_ ig gb
  intro x hx
  have n : x ∉ core v.R v.z := fun h => hx.2 (sub h)
  simp [TraceVacuum.field,hx.2,n]

end WallPath.Nonlinear.Audit

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
