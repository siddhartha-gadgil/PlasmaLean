/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateOne

/-! # One interval for the two measured magnetic surfaces -/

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

variable {a₀ B η ε₀ : ℝ}

structure PairedFractions (x : Zone v.a c 1) (Q : Fin 4 → Measure Kinetic.Book)
    (α : Fin 6 → ℝ) (ℓ a₀ B η : ℝ) : Prop where
  inner : Fractions x Q α (PhaseData.core v.pair.R v.pair.z) (Forms.torusMap v.pair.R v.pair.z)
    ℓ a₀ B η
  outer : Fractions x Q α (PhaseData.core v.pair.S v.pair.w) (Forms.torusMap v.pair.S v.pair.w)
    ℓ a₀ B η

def FractionAt (b : Family J x (Spatial.chargeUnit ε) M 10) (W : Set Space)
    (w Λ a₀ B η : ℝ) : Prop :=
  ∀ {L F K C : ℝ} {A D : Set Space} {S : ℝ → Ray.MatrixField}
    {y : Zone v.a c 0.9} {hi : Rel.Collision.A+7000 ≤ F} {α : Fin 6 → ℝ}
    {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
    {r : Measurement d} {Q : Fin 4 → Measure Kinetic.Book},
    Measured r y K C → ObservationDomain v W w Λ A D →
    (∀ i, Kinetic.Dynamics D r.system i (Q i)) → (∀ i, 0 ≤ α i) →
    PairedFractions (v:=v) x Q α (SI.light*Λ) a₀ B η

theorem actual (h : BothQuick b W w Λ a₀ ε₀) (j : BothLate b W w Λ B ε₀)
    (p : 0 < a₀) (q : a₀ < B) (t : 1 ≤ B)
    (u : ∀ i, ε₀ ≤ η/2 * unitFlux x (Forms.torusMap v.pair.R v.pair.z) i)
    (l : ∀ i, ε₀ ≤ η/2 * unitFlux x (Forms.torusMap v.pair.S v.pair.w) i) :
    FractionAt b W w Λ a₀ B η := by
  intro L F K C A D S y hi α d r Q m obs law pos
  obtain ⟨one,two⟩ := device r m.preserved obs law
  exact ⟨one.fractions m.preserved v.pair.one.emb m.preserved.clear.first
      (h.inner m obs law pos) (j.inner m obs law one.good) p q t u,
    two.fractions m.preserved v.pair.two.emb m.preserved.clear.second
      (h.outer m obs law pos) (j.outer m obs law two.good) p q t l⟩

theorem small_price {k : Preparation} (x : Zone k c 1) (e : EmbeddedTorus R Z)
    (h : 0 < η) :
    ∀ᶠ ε₀ in 𝓝[>] (0:ℝ), ∀ i, ε₀ ≤ η/2 * unitFlux x (Forms.torusMap R Z) i := by
  apply eventually_all.mpr
  intro i
  exact (ge_mem_nhds (mul_pos (half_pos h)
    (div_pos (flux_positive x e i) (by norm_num)))).filter_mono nhdsWithin_le_nhds

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
