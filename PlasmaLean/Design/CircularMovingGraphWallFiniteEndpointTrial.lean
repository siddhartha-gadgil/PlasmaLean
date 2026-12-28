/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEndpointCells

/-! # Independent endpoint and isotopy choices for both plasma regions -/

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


namespace Endpoint

/-- A material map may have a supplied path of cell diffeomorphisms, or
merely be a smooth endpoint close to the identity in position. -/
abbrev Candidate (D : Set Space) (δ : ℝ) (T : Space ≃ₜ Space) : Prop :=
  MaterialPath D T ∨ Slip D δ T

section One

variable {D K W : Set Space} {V B A L X : Space → Space} {T Φ : Space ≃ₜ Space}
    {δ : ℝ}

theorem Candidate.preserved (a : Candidate D δ T)
    (r : ∀ T, Slip D δ T → Relation.EqvGen (Step D) id ⇑T)
    (s : Side D B) (no : NoThrough D K B) : Preserved D (pushField T B - B) :=
  a.elim (fun m => m.preserved s no) (fun m => m.preserved (r T m) s no)

theorem Candidate.mass (a : Candidate D δ T) (s : Side D B) (γ : ℝ) :
    Mass D γ (density T) := a.elim (fun m => m.mass s γ) (fun m => m.mass s γ)

theorem Candidate.energy (a : Candidate D δ T) (w : Chart W V Φ) (s : Side D B) (p γ : ℝ) :
    excess D V B (pushField T B - B) (density T) p γ =
      plasmaEnergy D B (T.trans Φ) p γ - plasmaEnergy D B (Homeomorph.refl _) p γ :=
  a.elim (fun m => m.change w s p γ) (fun m => m.energy w s p γ)

theorem Candidate.moved (a : Candidate D δ T) (Φ : Space ≃ₜ Space) :
    T.trans Φ '' D = Φ '' D := a.elim (fun m => m.moved Φ) (fun m => m.moved Φ)

end One
end Endpoint

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {T S Φ : Space ≃ₜ Space}


namespace Trial

variable {δ : ℝ}

/-- The endpoints act independently and may use different certificates. -/
def endpoint (u : WallData v H μ p q b i o U J D W Ψ C) (r : Endpoint.Radius v δ)
    (a : Endpoint.Candidate (core v.R v.z) δ T)
    (d : Endpoint.Candidate (core v.S v.w \ core v.R v.z) δ S)
    (z : NullFlux (W \ core v.S v.w) Z) (γ : ℝ) : Trial v W γ where
  X := pushField T v.F - v.F
  Y := pushField S v.G - v.G
  Z := Z
  n := density T
  m := density S
  inner := a.preserved r.inner (inner_side v) (MaterialPath.inner_noThrough v)
  middle := d.preserved r.middle (middle_side u) (MaterialPath.middle_noThrough u)
  outer := z
  coreMass := a.mass (inner_side v) γ
  shellMass := d.mass (middle_side u) γ

theorem endpoint_change (r : Endpoint.Radius v δ)
    (a : Endpoint.Candidate (core v.R v.z) δ T)
    (d : Endpoint.Candidate (core v.S v.w \ core v.R v.z) δ S)
    (z : NullFlux (W \ core v.S v.w) Z) (γ : ℝ) (w : Motion i o Ψ W f g V Φ) :
    (endpoint u r a d z γ).changeEnergy H V μ p q =
      (plasmaEnergy (core v.R v.z) v.F (T.trans Φ) (μ*p) γ -
        plasmaEnergy (core v.R v.z) v.F (Homeomorph.refl _) (μ*p) γ) +
      (plasmaEnergy (core v.S v.w \ core v.R v.z) v.G (S.trans Φ) (μ*q) γ -
        plasmaEnergy (core v.S v.w \ core v.R v.z) v.G (Homeomorph.refl _) (μ*q) γ) +
      excess (W \ core v.S v.w) V (H+v.correction.Y) Z (fun _ => 1) 0 γ := by
  simp only [changeEnergy,endpoint,a.energy w.map (inner_side v),d.energy w.map (middle_side u)]

end Trial

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
