/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateFinal
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLongBand

/-! # Pooled crossing traffic and the late-count bound -/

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

variable {Q : Fin 4 → Measure Kinetic.Book} {r : Measurement d}
    {u₀ a C : ℝ}

theorem Law.mark_traffic (h : Law r A ((SI.light*Λ) • Forms.torusMap R Z) Q)
    (c : d.Preserved y r.cells) (e : EmbeddedTorus R Z)
    (f : Set.range (Forms.torusMap (Λ • R) (Λ • Z)) ⊆ shieldInner v W w Λ)
    (i : Fin 4) (m : MeasurableSet A) :
    traffic (Q i) A = 2 * unitFlux x (Forms.torusMap R Z) i * (SI.light*Λ)^2 := by
  have a := h.mark_count c e f i (σ:=1) abs_one
  have b := h.mark_count c e f i (σ:=-1) (by simp)
  rw [traffic,integral_congr_ae (h.data i m).all_sum]
  simp only [Pi.add_apply,count]
  rw [integral_add a.1 b.1,a.2,b.2]
  ring

theorem ClockData.majorant (h : ClockData P A i) (u₀ t : ℝ)
    (m : ∀ σ, ∃ G : Kinetic.Book → ℝ, Integrable G P ∧
      (∀ᵐ z ∂P, ((Encounter.late A σ u₀ z).card : ℝ) ≤ G z) ∧ (∫ z, G z ∂P) ≤ t) :
    lag P A u₀ ≤ 2 * t := by

  obtain ⟨G,a,g,j⟩ := m 1
  obtain ⟨H,b,k,l⟩ := m (-1)
  have e : ∀ᵐ z ∂P, tailCount A u₀ z ≤ G z + H z :=
    (g.and k).mono fun _ z => add_le_add z.1 z.2
  refine (integral_mono_ae (h.tail u₀) (a.add b) e).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add a b,two_mul]
  exact add_le_add j l

def RoofAt (b : Family J x (Spatial.chargeUnit ε) M 10) (W : Set Space)
    (R Z : ℝ → ℝ → ℝ) (w Λ C₀ : ℝ) : Prop :=
  ∀ {L F K C : ℝ} {D₀ D : Set Space} {S : ℝ → Ray.MatrixField}
    {y : Zone v.a c 0.9} {hi : Rel.Collision.A+7000 ≤ F} {α : Fin 6 → ℝ}
    {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
    {r : Measurement d} {Q : Fin 4 → Measure Kinetic.Book},
    Measured r y K C → ObservationDomain v W w Λ D₀ D →
    (∀ i, Kinetic.Dynamics D r.system i (Q i)) →
    Law r (Gross.region (PhaseData.core R Z) (SI.light*Λ)) ((SI.light*Λ) • Forms.torusMap R Z) Q →
    Set.range (Forms.torusMap (Λ • R) (Λ • Z)) ⊆ shieldInner v W w Λ →
    ∀ i : Fin 4, Roof (Q i) (Gross.region (PhaseData.core R Z) (SI.light*Λ))
      (SI.light*Λ) (α i.castSucc.castSucc) C₀

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
