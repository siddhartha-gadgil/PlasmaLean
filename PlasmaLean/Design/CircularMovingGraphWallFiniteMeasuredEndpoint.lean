/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteFieldError
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEndpoint

/-! # Material endpoint estimates in the deformed regions -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {γ h L : ℝ}

variable {T S Φ : Space ≃ₜ Space}

open FiniteLift

variable {η : ℝ}

def actual (v : TraceVacuum l j A M G F) (W : Set Space) (Φ T S : Space ≃ₜ Space)
    (V H Y : Space → Space) :=
  fieldError v W Φ V H (pushField (T.trans Φ) v.F) (pushField (S.trans Φ) v.G) Y

theorem Trial.endpoint_error (r : Endpoint.Radius v η)
    (a : Endpoint.Candidate (core v.R v.z) η T)
    (d : Endpoint.Candidate (core v.S v.w \ core v.R v.z) η S)
    (z : NullFlux (W \ core v.S v.w) Z)
    (γ : ℝ) (w : Chart W V Φ) :
    (Trial.endpoint u r a d z γ).moved Φ H V =
      actual v W Φ T S V H (pushField Φ (H+v.correction.Y+Z)) := by
  have c : ContDiff ℝ 1 Φ := w.smooth.of_le (by norm_num)
  simp only [Trial.moved,Trial.endpoint,actual,Euler.push_comp a.regular c,
    Euler.push_comp d.regular c,show ∀ A B : Space → Space, A+(B-A) = B from by intros; abel]

include u


/-- All three energy terms are evaluated on the actual image regions.
Only the maps at the observation time enter these energies. -/
theorem endpoint_measured (r : Endpoint.Radius v η) (w : Motion i o Ψ W f g V Φ)
    (a : Endpoint.Candidate (core v.R v.z) η T)
    (d : Endpoint.Candidate (core v.S v.w \ core v.R v.z) η S)
    (y : Allowed (W \ core v.S v.w) Φ (H+v.correction.Y) Y) :
    ∃ Z, ∃ z : NullFlux (W \ core v.S v.w) Z, ∀ γ : ℝ,
      (Trial.endpoint u r a d z γ).moved Φ H V = actual v W Φ T S V H Y ∧
      (Trial.endpoint u r a d z γ).changeEnergy H V μ p q =
      potential v W μ p q γ Φ (T.trans Φ) (S.trans Φ) Y - base v H W μ p q γ := by
  obtain ⟨Z,z,h⟩ := (allowed_iff (outer_side u) w.map).mp y
  refine ⟨Z,z,fun γ => ?_⟩
  refine ⟨by rw [Trial.endpoint_error u r a d z γ w.map,h],?_⟩
  rw [Trial.endpoint_change u r a d z γ w,vacuum_change (outer_side u).md w.smooth w.map,h,
    gap_image w.map]
  simp only [base,potential,show ⇑(Homeomorph.refl Space) = id from rfl,image_id]
  ring

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
