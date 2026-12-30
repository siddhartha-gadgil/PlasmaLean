/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateTotalCount

/-! # Intervals measured by the full count of one-direction passages -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t Δ : ℝ}

variable {d₀ η N : ℝ}

def count (T : Kinetic.Book → Finset ℝ) : Kinetic.Book → ℝ := fun z => (T z).card

/-- A passage chosen by one-direction count. The denominator includes the
last passage on any trajectory that stops or reaches the end of the pulse. -/
structure ReturnWindow (P : Measure Kinetic.Book) (A : Set Space) (i : Fin 4)
    (σ d₀ Δ η N : ℝ) : Prop where
  positive : 0 < N
  endpoints : 0 < d₀ ∧ d₀ < Δ
  good : ∀ᵐ z ∂P, Good A i z
  total : Integrable (count (times A σ)) P ∧ (∫ z, count (times A σ) z ∂P) = N
  immediate : ∀ᵐ z ∂P, ∀ t,
    t ∈ windowHits A σ d₀ Δ z ↔ t ∈ times A σ z ∧
      ∃ u ∈ times A (-σ) z, t < u ∧ u-t ∈ Ioc d₀ Δ ∧ ∀ s ∈ hits A z, t < s → u ≤ s
  early : Integrable (count (quick A σ d₀)) P ∧
    (∫ z, count (quick A σ d₀) z ∂P) ≤ η/2*N
  delayed : Integrable (count (late A σ Δ)) P ∧
    (∫ z, count (late A σ Δ) z ∂P) ≤ η/2*N
  fraction : Integrable (count (windowHits A σ d₀ Δ)) P ∧
    (∫ z, count (windowHits A σ d₀ Δ) z ∂P) / N ∈ Icc (1-η) 1

theorem return_window (pn : 0 < N) (p : 0 < d₀) (q : d₀ < Δ)
    (g : ∀ᵐ z ∂P, Good A i z)
    (H : Integrable (count (times A σ)) P) (m : (∫ z, count (times A σ) z ∂P) = N)
    (a : Integrable (count (quick A σ d₀)) P)
    (l : (∫ z, count (quick A σ d₀) z ∂P) ≤ η/2*N)
    (b : Integrable (count (quick A σ Δ)) P)
    (r : (∫ z, count (late A σ Δ) z ∂P) ≤ η/2*N) :
    ReturnWindow P A i σ d₀ Δ η N := by
  have t : count (late A σ Δ) = fun z => count (times A σ) z - count (quick A σ Δ) z := by
    ext z
    simp only [count,late,Finset.card_sdiff_of_subset (quick_subset _ _ _ _),
      Nat.cast_sub (Finset.card_le_card (quick_subset _ _ _ _))]
  have j : Integrable (count (late A σ Δ)) P := t.symm ▸ H.sub b
  have e : count (windowHits A σ d₀ Δ) =
      fun z => count (times A σ) z - count (quick A σ d₀) z - count (late A σ Δ) z :=
    funext fun _ => window_count q.le
  refine ⟨pn,⟨p,q⟩,g,⟨H,m⟩,g.mono fun _ u _ => u.immediate,⟨a,l⟩,⟨j,r⟩,?_⟩
  rw [e]
  refine ⟨(H.sub a).sub j,?_⟩
  have E : Integrable (fun z => count (times A σ) z - count (quick A σ d₀) z) P :=
    H.sub a
  rw [integral_sub E j,integral_sub H a,m,mem_Icc,le_div_iff₀ pn,div_le_iff₀ pn]
  have v : 0 ≤ ∫ z, count (quick A σ d₀) z ∂P := integral_nonneg fun _ => Nat.cast_nonneg _
  have w : 0 ≤ ∫ z, count (late A σ Δ) z ∂P := integral_nonneg fun _ => Nat.cast_nonneg _
  constructor <;> linarith only [l,r,v,w]

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
