/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageOriginal
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRatioTorus

/-! # Compare absolute contacts with the population and the gross flux -/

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

variable {B : Space → Space} {k : Collar B} {U V : Set Space} {r₀ : Patch k U}
    {t : ℝ} {ψ : ℕ → ℝ → ℝ} {κ : ℕ → ℝ} {N : ℝ}

variable {P : Measure Book} {K C E Y : ℝ} {r : Measurement d}

variable {α₀ L₀ H₀ l joules : ℝ} {Q : Fin 4 → Measure Book}
    {X : Gross.Angle → Space} {T : Set Space}

/-- The constants bound absolute counts for all four thermal species.
There is no division by the initial population of thermal helium. -/
def Counts (Q : Fin 4 → Measure Book) (U : Set Space) (α : Fin 6 → ℝ)
    (ℓ L₀ H₀ : ℝ) : Prop :=
  ∀ i : Fin 4,
    let a := Rapid.reduction (α i.castSucc.castSucc)
    (Q i).real (reaching U ℓ) ∈ Icc (L₀ / a * ℓ^2) (H₀ / a * ℓ^2)

theorem geometric_ceiling [IsFiniteMeasure P] {H Z a : ℝ}
    (p : 0 < ℓ) (e : 0 < a) (n : 0 < Z)
    (w : P.real (Crossing.residents (Gross.region T ℓ) 0) = ℓ^3 * Z)
    (h : P.real (reaching U ℓ) ≤ H / a * ℓ^2) :
    AllContacts P U T ℓ (H / Z / (a * ℓ)) := by
  have j := mul_pos (pow_pos p 3) n
  have b := measure_ne_top P (Crossing.residents (Gross.region T ℓ) 0)
  rw [AllContacts,← ENNReal.ofReal_toReal b,← measureReal_def,w,← ENNReal.ofReal_mul' j.le,
    ← ENNReal.ofReal_toReal (measure_ne_top P (reaching U ℓ))]
  exact ENNReal.ofReal_le_ofReal (h.trans_eq (by field_simp))

theorem Counts.bounds (price : Counts Q U α (SI.light*Λ) L₀ H₀)
    (h : Measured r y K C) (obs : ObservationDomain v W w Λ A D)
    (j : PulseSpecies) (g : Process D r.system (position j) (Q (position j)))
    (me : MeasurableSet T) (vol : 0 < volume.real T)
    (sh : expand Λ T ⊆ shieldInner v W w Λ) :
    let E := Gross.initial T j
    let a := Rapid.scale j α (SI.light*Λ)
    Floor (Q (position j)) U T (SI.light*Λ) (L₀ / E / a) ∧
    AllContacts (Q (position j)) U T (SI.light*Λ) (H₀ / E / a) := by
  have := g.finite
  have p := mul_pos light_pos d.length
  have n := Gross.initial_pos vol j
  have e := one_pos.trans_le (Rapid.one_le_reduction (α (position j).castSucc.castSucc))
  have f := resident_mass h.preserved obs g me vol sh
  exact ⟨geometric_floor p e n f (price _).1,geometric_ceiling p e n f (price _).2⟩

end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
