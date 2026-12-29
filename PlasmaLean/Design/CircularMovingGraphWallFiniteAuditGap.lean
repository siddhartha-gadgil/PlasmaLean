/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteAuditDensity

/-! # Subtracting the orthogonal vacuum loss for every admissible mass -/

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

/-- A harmonic reference for the moved gap, together with the two exact
quadratic estimates. Its choice precedes the exponent and the trial. -/
def Sharp (v : TraceVacuum l j A M G F) (H V : Space → Space)
    (μ p q : ℝ) (W : Set Space) (f g : Label) (i o : CurvedFace)
    (C : ℝ) (Φ : Space ≃ₜ Space) : Prop :=
  ∃ y : Space → Space, Allowed (W \ core v.S v.w) Φ (H+v.correction.Y) y ∧
    HarmonicField (Φ '' (W \ core v.S v.w)) y ∧
    (∀ Y, Allowed (W \ core v.S v.w) Φ (H+v.correction.Y) Y →
      Load.energy (Φ '' (W \ core v.S v.w)) Y =
        Load.energy (Φ '' (W \ core v.S v.w)) y +
        Load.energy (Φ '' (W \ core v.S v.w)) (Y-y)) ∧
    ∀ γ > (1:ℝ), ∀ r : Trial v W γ,
    let loss := Load.energy (Φ '' (W \ core v.S v.w))
      (pushField Φ (H+v.correction.Y+r.Z) - y)
    let R := r.changeEnergy H V μ p q - shape i o f g C - loss
    r.internal V μ p q ≤ R ∧
      μ*q*(densityDistance r Φ)^2 ≤ 2*volume.real W*R

/-- Keep both plasma data fixed while minimizing only the vacuum norm.
This retains the exact square of the discarded physical field. -/
theorem sharp (u : WallData v H μ p q b i o U J D W Ψ C)
    (pm : 0 ≤ μ) (pq : q ≤ p) (qq : 0 ≤ q)
    (w : Motion i o Ψ W f g V Φ) (hb : TrialBound v H V μ p q W f g i o C) :
    Sharp v H V μ p q W f g i o C Φ := by
  have s := outer_side u
  obtain ⟨y,a,t,l⟩ := harmonic_vacuum s w.map
  obtain ⟨Z,z,e⟩ := (allowed_iff s w.map).mp a
  refine ⟨y,a,t,fun Y h => (l Y h).1,?_⟩
  intro γ pg r loss R
  let r₀ : Trial v W γ := {r with Z := Z, outer := z}
  have b := (l _ ((allowed_iff s w.map).mpr ⟨r.Z,r.outer,rfl⟩)).1
  have split : r.changeEnergy H V μ p q = r₀.changeEnergy H V μ p q + loss := by
    simp only [r₀,Trial.changeEnergy,vacuum_change s.md w.smooth w.map,e,b,loss]
    ring
  obtain ⟨_,_,a₀,j⟩ := hb γ pg r₀
  have h : (i.loadHalf f + o.loadHalf g)/C ≤ r₀.field H V :=
    (div_le_iff₀ u.pos).mpr (by rw [mul_comm]; exact a₀)
  have m : r.internal V μ p q ≤ R := by
    change r₀.internal V μ p q ≤ R
    unfold R shape
    linarith only [split,j,h]
  exact ⟨m,(density_bound u w r pg pm pq qq).trans (mul_le_mul_of_nonneg_left m (by positivity))⟩

end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
