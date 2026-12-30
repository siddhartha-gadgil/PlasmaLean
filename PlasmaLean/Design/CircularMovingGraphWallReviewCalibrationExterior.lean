/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationFaces

/-! # Use the incident continuation at the vessel wall and the fourth pressure trace -/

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

include u

theorem outer (d : Bands Ψ i o W) :
    Complete (W \ core v.S v.w) (H + v.correction.Y) := by
  have e : closure (interior (core v.S v.w)ᶜ) = (core v.S v.w)ᶜ := by
    rw [← u.outer,← image_compl_eq Ψ.bijective,← Ψ.image_interior,← Ψ.image_closure,
      exterior_closed o u.ref.oo]
  have z := exterior_boundary (outer_solid u) e
  obtain ⟨Ω,vac,sub,_⟩ := u.pressure.2.2.1
  have g : closure W ⊆ Ω := u.wall.inside.trans (interior_subset.trans sub)
  have m : Data (interior (core v.S v.w)ᶜ) (closure W \ core v.S v.w)
      (H + v.correction.Y) := by
    refine ⟨isOpen_interior,u.wall.cp.of_isClosed_subset
      (isClosed_closure.sdiff v.dom.oo) sdiff_subset,?_,?_,?_,?_⟩
    · rw [z]
      rintro _ ⟨x,rfl⟩
      have q : movedPoint Ψ o x ∈ closure (core v.S v.w) := by
        rw [(outer_solid u).cl]
        exact Or.inr (mem_range_self _)
      exact ⟨subset_closure (u.gap q),(outer_solid u).not_mem x⟩
    · rw [e]
      exact fun _ h => h.2
    · rw [z]
      exact measured u.reg d.second u.last (outer_trace u) v.tangent₄
    intro x hx
    filter_upwards [vac.isOpen.mem_nhds (g hx.1)] with y hy ey
    rw [e] at ey
    have r : closure ({y} : Set Space) ⊆ Ω := by
      rw [closure_singleton]; exact singleton_subset_iff.mpr hy
    obtain ⟨c,a,k⟩ := WallVacuum.corrected_local vac r v.correction
      (singleton_subset_iff.mpr ey) e
    exact ⟨c.contDiffAt (vac.isOpen.mem_nhds hy),a y (mem_singleton _),k y (mem_singleton _)⟩
  exact m.complete (closure_minimal (fun _ h => ⟨subset_closure h.1,h.2⟩)
    (isClosed_closure.sdiff v.dom.oo))

end CollarField

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
