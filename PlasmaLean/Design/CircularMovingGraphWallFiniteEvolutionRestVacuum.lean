/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionTrace

/-! # Static Maxwell equation and exact initial vacuum energy -/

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


namespace Rest

theorem transport (B : Space → Space) : pushField (Homeomorph.refl Space) B = B := by
  funext x
  simp [pushField,Homeomorph.refl,ContinuousLinearMap.det]

include u

/-- The corrected launch field already solves the Maxwell problem in
the unperturbed gap. The gradient correction is visible to the closed tests. -/
theorem vacuum : Gap.Static (W \ core v.S v.w) (H+v.correction.Y) (Homeomorph.refl _)
    (H+v.correction.Y) := by
  obtain ⟨Ω,vac,sub,_⟩ := u.pressure.2.2.1
  have inc : closure (W \ core v.S v.w) ⊆ Ω :=
    (closure_mono sdiff_subset).trans (u.wall.inside.trans (interior_subset.trans sub))
  have a := outer_side u
  have m := side_mem a
  have r := corrected_visible a.cp a.md vac inc v.correction (fun _ h => h.2) m
  constructor
  · rw [Allowed,transport,Homeomorph.refl_apply,image_id]
    exact ⟨m,fun _ _ => rfl⟩
  simp only [Homeomorph.refl_apply,image_id]
  intro X h
  exact (integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)).trans
    (h.orthogonal a.cp m r)

/-- No loss in the minimum-energy comparison at the identity chart. -/
theorem vacuum_energy :
    Gap.minimum (W \ core v.S v.w) (H+v.correction.Y) (Homeomorph.refl _) =
      Load.energy (W \ core v.S v.w) (H+v.correction.Y) := by
  have h := vacuum u
  apply IsLeast.csInf_eq
  refine ⟨⟨_,h.flux,by rw [Homeomorph.refl_apply,image_id]⟩,?_⟩
  rintro _ ⟨Y,y,rfl⟩
  have e := Gap.Static.least (R := fun _ => Homeomorph.refl Space) (t := 0) h (outer_side u) y
  simpa only [Homeomorph.refl_apply,image_id] using e

end Rest

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
