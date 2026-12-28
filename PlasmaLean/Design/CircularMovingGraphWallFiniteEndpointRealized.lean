/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEndpointError

public import PlasmaLean.Design.CircularMovingGraphWallFinitePhysical

/-! # Eulerian energy of an endpoint trial -/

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


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {T S Φ : Space ≃ₜ Space}


variable {η γ : ℝ}
include u

/-- All three energy terms are evaluated on the actual image regions.
Only the maps at the observation time enter these energies. -/
theorem endpoint_realized (r : Endpoint.Radius v η) (w : Motion i o Ψ W f g V Φ)
    (a : Endpoint.Candidate (core v.R v.z) η T)
    (d : Endpoint.Candidate (core v.S v.w \ core v.R v.z) η S)
    (y : Allowed (W \ core v.S v.w) Φ (H+v.correction.Y) Y) :
    ∃ Z, ∃ z : NullFlux (W \ core v.S v.w) Z, ∀ γ : ℝ,
      (Trial.endpoint u r a d z γ).changeEnergy H V μ p q =
      potential v W μ p q γ Φ (T.trans Φ) (S.trans Φ) Y - base v H W μ p q γ := by
  obtain ⟨Z,z,h⟩ := (allowed_iff (outer_side u) w.map).mp y
  refine ⟨Z,z,fun γ => ?_⟩
  rw [Trial.endpoint_change u r a d z γ w,vacuum_change (outer_side u).md w.smooth w.map,h,
    gap_image w.map]
  simp only [base,potential,show ⇑(Homeomorph.refl Space) = id from rfl,image_id]
  ring

theorem endpoint_physical_bound (c : Endpoint.Radius v η) (w : Motion i o Ψ W f g V Φ)
    (r : TrialBound v H V μ p q W f g i o C) (pm : 0 ≤ μ) (pp : 0 ≤ p) (pq : 0 ≤ q)
    (a : Endpoint.Candidate (core v.R v.z) η T)
    (d : Endpoint.Candidate (core v.S v.w \ core v.R v.z) η S)
    (y : Allowed (W \ core v.S v.w) Φ (H+v.correction.Y) Y) (pg : 1 < γ) :
    let E := potential v W μ p q γ Φ (T.trans Φ) (S.trans Φ) Y - base v H W μ p q γ
    shape i o f g C ≤ E ∧
    μ * min p q * densityError v T S Φ ^ 2 ≤ 2 * volume.real W * (E - shape i o f g C) := by
  intro E
  obtain ⟨Z,z,eq⟩ := endpoint_realized u c w a d y
  let t := Trial.endpoint u c a d z γ
  obtain ⟨_,n,k,l⟩ := r γ pg t
  have h : (i.loadHalf f + o.loadHalf g)/C ≤ t.field H V :=
    (div_le_iff₀ u.pos).mpr (by rw [mul_comm]; exact k)
  have e : t.changeEnergy H V μ p q = E := eq γ
  have j : t.internal V μ p q ≤ E - shape i o f g C := by
    unfold shape
    linarith only [h,e,l]
  exact ⟨by linarith only [j,n],(Trial.endpoint_density u c a d z pg w pm pp pq).trans
    (mul_le_mul_of_nonneg_left j (by positivity))⟩

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
