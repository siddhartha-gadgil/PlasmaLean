/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationCells

/-! # The four measured Fourier traces furnish smooth retractions -/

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

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

namespace CollarField
open Geometry Audit.Custom

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : VectorModes} {H : Space → Space}
    {v : TraceVacuum l j (evaluated A) (evaluated M) (evaluated G) (evaluated F)} (u : WallData v H μ p q b i o U J D W Ψ C)

theorem measured {a : VectorModes} {B : Space → Space} {T : Plane → Space}
    (h : RegularMove Ψ) (m : Audit.Custom.Normal Ψ i) (r : movedPoint Ψ i = T)
    (e : ∀ z, B (T z) = l • evaluated a z)
    (t : ∀ z, ∃ w, fderiv ℝ T z w = l • evaluated a z) :
    Reach (range (movedPoint Ψ i)) B := by
  apply reach h m
  · rw [r,show B ∘ T = (fun z => l • evaluated a z) from funext e]
    exact (show ContDiff ℝ 14 (fun _ : Plane => l) from contDiff_const).smul (evaluated_fourteen a)
  intro z
  obtain ⟨w,k⟩ := t z
  rw [r,e,← k,← r]
  exact Geometry.perpendicular h i z w

include u

theorem both (d : Bands Ψ i o W) :
    Reach (range (movedPoint Ψ i) ∪ range (movedPoint Ψ o)) v.G := by
  have a := measured u.reg d.first u.first v.trace₂ v.tangent₂
  have t := measured u.reg d.second u.last v.trace₃ v.tangent₃
  apply a.join (N:=d.first.band) t
  · rintro _ ⟨p,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      ((Geometry.strip_open _).mem_nhds (Geometry.strip_mem d.first p)) (subset_band _))
  rw [(Geometry.compact d.first u.reg).isClosed.closure_eq]
  rintro _ ⟨p,rfl⟩ hp
  exact Set.disjoint_left.mp d.disjoint hp (sheet_mem d.second p)

theorem inner (d : Bands Ψ i o W) : Complete (core v.R v.z) v.F := by
  apply side (inner_side v) v.dom.oi rfl
  rw [boundary (inner_solid u)]
  exact measured u.reg d.first u.first v.trace₁ v.tangent₁

theorem middle (d : Bands Ψ i o W) : Complete (core v.S v.w \ core v.R v.z) v.G := by
  have e : closure (core v.S v.w \ closure (core v.R v.z)) =
      closure (core v.S v.w) \ core v.R v.z := by
    rw [← u.inner,← u.outer,← Ψ.image_closure,← Ψ.image_closure,← image_sdiff Ψ.injective,
      ← image_sdiff Ψ.injective,← Ψ.image_closure]
    exact congrArg (fun s => Ψ '' s) (i.closure_annulus o u.ref.oi u.ref.nest)
  have g : closure (core v.S v.w \ closure (core v.R v.z)) =
      closure (core v.S v.w \ core v.R v.z) := by
    refine Subset.antisymm (closure_mono (fun _ h => ⟨h.1,fun a => h.2 (subset_closure a)⟩)) ?_
    rw [e]
    exact closure_minimal (fun _ h => ⟨subset_closure h.1,h.2⟩)
      (isClosed_closure.sdiff v.dom.oi)
  apply side (middle_side u) (v.dom.oo.sdiff isClosed_closure) g
  rw [rings (inner_solid u) (outer_solid u) v.nested e]
  exact both u d

end CollarField

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
