/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitJoint

/-! # Physical representatives of all six momentum populations -/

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

namespace RegionalLimit

/-- Stopped phase representatives determine the whole L¹ cell up to
a.e. equality by setting their values to zero beyond the stop. -/
theorem stopped_meas {f : Fin 6 → X → Space → ℝ}
    (m : ∀ i, Measurable (Function.uncurry (f i)))
    (a : ∀ᵐ x ∂σ, StoppedCell P s R (u x))
    (k : ∀ i, ∀ᵐ x ∂σ, (fun p => u x (i,p)) =ᵐ[Average.ν R] f i x) :
    AEStronglyMeasurable u σ := by
  let g (i : Fin 6) (x : X) := (closedBall (0:Space) R).indicator (f i x)
  have j (i : Fin 6) : Measurable (Function.uncurry (g i)) :=
    (m i).indicator (measurableSet_closedBall.preimage measurable_snd)
  apply of_joint j
  intro i
  filter_upwards [a,k i] with x h l
  filter_upwards [species_ae h.support i,(ae_restrict_iff' measurableSet_closedBall).mp l]
    with y w e
  dsimp only [g]
  by_cases b : y ∈ closedBall (0:Space) R
  · rw [indicator_of_mem b,e b]
  · rw [indicator_of_notMem b,w b]

/-- Direct bridge from the a.e. velocity-averaging conclusion. Only
joint measurability in the kinetic variables is needed. -/
theorem of_phases {D : Fin 6 → ℕ → X → Space → ℝ} {f : Fin 6 → X → Space → ℝ}
    (c : Continuous s.w.χ) (d : Continuous s.v.χ)
    (i : ∀ l n, Measurable (Function.uncurry (D l n)))
    (j : ∀ l, Measurable (Function.uncurry (f l)))
    (a : ∀ n, ∀ᵐ x ∂σ, StoppedCell P s R (U n x))
    (b : ∀ᵐ x ∂σ, StoppedCell P s R (u x))
    (g : ∀ l n, ∀ᵐ x ∂σ, (fun p => U n x (l,p)) =ᵐ[Average.ν R] D l n x)
    (k : ∀ l, ∀ᵐ x ∂σ, (fun p => u x (l,p)) =ᵐ[Average.ν R] f l x)
    (m : ∀ l, ∀ᵐ x ∂σ, ∀ φ : Space → ℝ, Continuous φ →
      Tendsto (fun n => average (Average.ν R) φ (D l n) x) atTop
        (𝓝 (average (Average.ν R) φ (f l) x))) :
    RegionalLimit σ P s R U u :=
  of_moments c d (fun n => stopped_meas (fun l => i l n) (a n) (fun l => g l n))
    (stopped_meas j b k) a b g k m

end RegionalLimit

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
