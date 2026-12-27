/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitLaw

/-! # Joint velocity-averaging limits on a space-time region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species Rel.Transfer Mild
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {σ : Measure X}
    {P : Parameters} {s : Sensors} {R : ℝ} {U : ℕ → X → Mild.Cell} {u : X → Mild.Cell}

/-- Measurable physical momentum fibers and a simultaneous a.e. limit of
their continuous velocity averages on a fixed space-time region. -/
structure RegionalLimit (σ : Measure X) (P : Parameters) (s : Sensors) (R : ℝ)
    (U : ℕ → X → Mild.Cell) (u : X → Mild.Cell) : Prop where
  seq : ∀ n, AEStronglyMeasurable (U n) σ
  limit : AEStronglyMeasurable u σ
  cells : ∀ᵐ x ∂σ, CellLimit P s R (fun n => U n x) (u x)

namespace RegionalLimit

/-- Use the a.e. conclusion of velocity averaging for each slot of the
same subsequence. Representatives need only agree on the stopped ball. -/
theorem of_moments {D : Fin 6 → ℕ → X → Space → ℝ} {f : Fin 6 → X → Space → ℝ}
    (c : Continuous s.w.χ) (d : Continuous s.v.χ)
    (i : ∀ n, AEStronglyMeasurable (U n) σ) (j : AEStronglyMeasurable u σ)
    (a : ∀ n, ∀ᵐ x ∂σ, StoppedCell P s R (U n x))
    (b : ∀ᵐ x ∂σ, StoppedCell P s R (u x))
    (g : ∀ l n, ∀ᵐ x ∂σ, (fun p => U n x (l,p)) =ᵐ[Average.ν R] D l n x)
    (k : ∀ l, ∀ᵐ x ∂σ, (fun p => u x (l,p)) =ᵐ[Average.ν R] f l x)
    (m : ∀ l, ∀ᵐ x ∂σ, ∀ φ : Space → ℝ, Continuous φ →
      Tendsto (fun n => average (Average.ν R) φ (D l n) x) atTop
        (𝓝 (average (Average.ν R) φ (f l) x))) :
    RegionalLimit σ P s R U u := by
  refine ⟨i,j,?_⟩
  filter_upwards [ae_all_iff.mpr a,b,ae_all_iff.mpr (fun l => ae_all_iff.mpr (g l)),
    ae_all_iff.mpr k,ae_all_iff.mpr m] with x y z p q t
  refine ⟨c,d,y,z,?_⟩
  intro l φ h
  have e (n : ℕ) : (∫ r, φ r * U n x (l,r) ∂Average.ν R) =
      average (Average.ν R) φ (D l n) x := by
    apply integral_congr_ae
    filter_upwards [p l n] with r w
    rw [w]
  have w : (∫ r, φ r * u x (l,r) ∂Average.ν R) =
      average (Average.ν R) φ (f l) x := by
    apply integral_congr_ae
    filter_upwards [q l] with r f
    rw [f]
  simp_rw [e,w]
  exact t l φ h

/-- Phase and fuel ceilings and support are inherited on each representative. -/
theorem states (h : RegionalLimit σ P s R U u) :
    (∀ n, ∀ᵐ x ∂σ, StoppedCell P s R (U n x)) ∧ (∀ᵐ x ∂σ, StoppedCell P s R (u x)) :=
  ⟨fun n => h.cells.mono fun _ e => e.seq n,h.cells.mono fun _ e => e.limit⟩

end RegionalLimit

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
