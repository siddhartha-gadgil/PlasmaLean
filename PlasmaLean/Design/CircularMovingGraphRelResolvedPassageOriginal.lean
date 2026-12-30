/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageCriterion
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRatioFloor
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticRapidValid
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableDenominator

/-! # Positive absolute and relative visit counts for each fuel and electrons -/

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

/-- These lower estimates use only the homogeneous phase and its
observation law. In particular there is no restriction on the rates
of the other species. -/
theorem Patch.original (r₀ : Patch k U) (ck : Smooth k) (f : Geometry k v ε U)
    (x : Zone v.a c 1) (W : Set Space) (j : PulseSpecies) :
    ∃ H > (0:ℝ), Adequate r₀ v x ε W (position j) H := by
  obtain ⟨E,p,e⟩ := r₀.lower (v:=v) ck x j
  refine r₀.adequate ck f x W (position j) p ?_
  intro w Λ L F M A D S u J y hi b α d r
  exact e r

theorem geometric_floor {H Z a ℓ : ℝ} {T : Set Space}
    (p : 0 < ℓ) (e : 0 < a) (n : 0 < Z)
    (w : P.real (Crossing.residents (Gross.region T ℓ) 0) = ℓ^3 * Z)
    (h : H / a * ℓ^2 ≤ P.real (reaching U ℓ)) :
    Floor P U T ℓ (H / Z / (a * ℓ)) := by
  have j := mul_pos (pow_pos p 3) n
  have b : P (Crossing.residents (Gross.region T ℓ) 0) ≠ ⊤ :=
    fun q => by rw [measureReal_def,q,ENNReal.toReal_top] at w; exact j.ne w
  rw [Floor,← ENNReal.ofReal_toReal b,← measureReal_def,w,← ENNReal.ofReal_mul' j.le]
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_toReal_le
  exact le_trans (le_of_eq (by field_simp : H / Z / (a * ℓ) * (ℓ^3 * Z) = H / a * ℓ^2)) h

theorem Adequate.fraction {j : PulseSpecies} {T : Set Space}
    (e : Adequate r₀ v x ε W (position j) Y)
    (h : Measured r y K C) (obs : ObservationDomain v W w Λ A D)
    (o : expand Λ k.Ω ⊆ shieldInner v W w Λ) (g : Process D r.system (position j) P)
    (l : 1 ≤ SI.light*Λ) (q : 0 ≤ α (position j).castSucc.castSucc)
    (d₀ : Only (r₀.m.localize k.h) (tsupport r₀.η) U (SI.light*Λ))
    (me : MeasurableSet T) (vol : 0 < volume.real T)
    (sh : expand Λ T ⊆ shieldInner v W w Λ) :
    Floor P U T (SI.light*Λ) (Y / Gross.initial T j / Rapid.scale j α (SI.light*Λ)) :=
  geometric_floor (one_pos.trans_le l) (one_pos.trans_le (Rapid.one_le_reduction _))
    (Gross.initial_pos vol j) (resident_mass h.preserved obs g me vol sh)
    (e h obs o g l q d₀)

end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
