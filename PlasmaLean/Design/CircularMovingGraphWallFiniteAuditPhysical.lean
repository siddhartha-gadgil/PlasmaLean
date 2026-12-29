/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteAuditRigidity
public import PlasmaLean.Design.CircularMovingGraphWallFiniteAuditGap

/-! # Physical interpretation and attainment of the equality case -/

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

namespace Audit
open FiniteLift WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {γ h L : ℝ}

variable {T S Φ : Space ≃ₜ Space}

/-- The exact pushed magnetic field agrees with the reference field for a zero increment. -/
theorem field_refl {X : Space → Space} {D : Set Space}
    (z : X =ᵐ[volume.restrict D] 0) (B : Space → Space) :
    pushField (Homeomorph.refl _) (B+X) =ᵐ[volume.restrict D] B := by
  filter_upwards [z] with x hx
  simpa [pushField,Homeomorph.refl,ContinuousLinearMap.det] using
    (show B x + X x = B x by rw [hx,Pi.zero_apply,add_zero])

/-- The reference density has unchanged physical representative. -/
theorem mass_refl {m : Space → ℝ} {D : Set Space}
    (z : m =ᵐ[volume.restrict D] (fun _ => 1)) :
    pushMass (Homeomorph.refl _) m =ᵐ[volume.restrict D] (fun _ => 1) := by
  filter_upwards [z] with x hx
  simpa [pushMass,Homeomorph.refl,ContinuousLinearMap.det] using hx

/-- Equality fixes all five physical fields in the regions they occupy. -/
theorem Unchanged.physical {r : Trial v W γ} (z : Unchanged r f g V Φ) (H : Space → Space) :
    pushField Φ (v.F+r.X) =ᵐ[volume.restrict (core v.R v.z)] v.F ∧
    pushField Φ (v.G+r.Y) =ᵐ[volume.restrict (core v.S v.w \ core v.R v.z)] v.G ∧
    pushField Φ (H+v.correction.Y+r.Z) =ᵐ[volume.restrict (W \ core v.S v.w)] (H+v.correction.Y) ∧
    pushMass Φ r.n =ᵐ[volume.restrict (core v.R v.z)] (fun _ => 1) ∧
    pushMass Φ r.m =ᵐ[volume.restrict (core v.S v.w \ core v.R v.z)] (fun _ => 1) := by
  rw [z.chart]
  exact ⟨field_refl z.coreField _,field_refl z.shellField _,field_refl z.gapField _,
    mass_refl z.coreDensity,mass_refl z.shellDensity⟩

/-- An unchanged region contributes zero excess even for other representatives. -/
theorem excess_zero {D : Set Space} {X : Space → Space} {m : Space → ℝ}
    (hx : X =ᵐ[volume.restrict D] 0) (hn : m =ᵐ[volume.restrict D] (fun _ => 1))
    (B : Space → Space) (p γ : ℝ) : excess D 0 B X m p γ = 0 := by
  refine sub_eq_zero.mpr (integral_congr_ae ?_)
  filter_upwards [hx,hn] with x h k
  have d : (ContinuousLinearMap.id ℝ Space).det = 1 := LinearMap.det_id
  simp [stored,pathJac,initial,d,h,k]

/-- Attainment in the sharp mass and flux class. -/
theorem Unchanged.attains {r : Trial v W γ} (z : Unchanged r f g V Φ)
    (H : Space → Space) (μ p q : ℝ) : r.changeEnergy H V μ p q = 0 := by
  rw [z.disp,Trial.changeEnergy,excess_zero z.coreField z.coreDensity,
    excess_zero z.shellField z.shellDensity,excess_zero z.gapField Filter.EventuallyEq.rfl]
  simp

end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
