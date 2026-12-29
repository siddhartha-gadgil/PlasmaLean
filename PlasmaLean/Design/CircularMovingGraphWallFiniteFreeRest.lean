/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallFiniteFreeTransfer

/-! # The equality case for an arbitrary lift in physical space -/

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

variable {γ : ℝ}

/-- Equality in the physical volumes. In this formulation the displacement
may be nonzero away from the two sheets. -/
structure AtRest (H : Space → Space) (r : Trial v W γ) (f g : Label)
    (Φ : Space ≃ₜ Space) : Prop where
  inner : f = 0
  outer : g = 0
  coreField : pushField Φ (v.F+r.X) =ᵐ[volume.restrict (core v.R v.z)] v.F
  shellField : pushField Φ (v.G+r.Y) =ᵐ[volume.restrict (core v.S v.w \ core v.R v.z)] v.G
  gapField : pushField Φ (H+v.correction.Y+r.Z) =ᵐ[volume.restrict (W \ core v.S v.w)] (H+v.correction.Y)
  coreDensity : pushMass Φ r.n =ᵐ[volume.restrict (core v.R v.z)] (fun _ => 1)
  shellDensity : pushMass Φ r.m =ᵐ[volume.restrict (core v.S v.w \ core v.R v.z)] (fun _ => 1)

theorem SameTrial.rest {r s : Trial v W γ}
    (h : SameTrial H μ p q V X Φ χ r s)
    (e : Unchanged s f g X χ) : AtRest H r f g Φ := by
  have idf (B : Space → Space) : pushField χ B = B := by
    rw [e.chart]
    funext x
    simp [pushField,Homeomorph.refl,ContinuousLinearMap.det]
  have idm (n : Space → ℝ) : pushMass χ n = n := by
    rw [e.chart]
    funext x
    simp [pushMass,Homeomorph.refl,ContinuousLinearMap.det]
  refine ⟨e.inner,e.outer,?_,?_,?_,?_,?_⟩
  · rw [h.coreField,idf]
    simpa using (Filter.EventuallyEq.rfl (f := v.F)).add e.coreField
  · rw [h.shellField,idf]
    simpa using (Filter.EventuallyEq.rfl (f := v.G)).add e.shellField
  · rw [h.gapField,idf]
    simpa using (Filter.EventuallyEq.rfl (f := H+v.correction.Y)).add e.gapField
  · rw [h.coreDensity,idm]
    exact e.coreDensity
  rw [h.shellDensity,idm]
  exact e.shellDensity

end WallPath.Nonlinear.Audit

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
