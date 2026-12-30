/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumGrowth
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumEdgeOpposed

/-! # The fast tritium obstruction for directional electric meters -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Tritium
open _root_.PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Relaxation Conduction.Transit.Heat Sample Transport Rel.Average
open Rel.Transfer Rel.Kernel.Local.Reaction
variable {a h g : Space → ℝ} {i : Fin 6}

variable {β' : Fin 6 → ℝ} {dd : BalancedPulse b W S w Λ L F hi (fun i z => β' i/z^3)}
  {r : Measurement dc} {r' : Measurement dd} {U : Set Space} {H : Species.Phase → ℝ}

variable {G G' : Space → Space → ℝ} {C R : ℝ}

variable {σ : ℝ}

variable {θ : ℝ → Fin 6 → ℝ}
    {device : ∀ t : ℝ, BalancedPulse b W S w Λ L F hi (fun i z => θ t i/z^3)}

open Sensor
variable {E : Space}

/-- Keeping the launch and polarization fixed, an arbitrarily cold open
patch can be chosen before the (large, fixed) deuterium rate. Then a
sufficiently thin rim and a sufficiently small relative tolerance work for
every family with fixed remaining rates except fast tritium. -/
def Excess (d₀ : BalancedPulse b W S w Λ L F hi rate) (E : Space) : Prop :=
  ∀ δ₀ > (0:ℝ), ∃ U : Set Space, IsOpen U ∧ U.Nonempty ∧ U ⊆ rim v w Λ δ₀ ∧
    ∀ᶠ R : ℝ in atTop, ∀ᶠ δ in 𝓝[>] (0:ℝ),
      let D := U ∪ rim v w Λ δ
      MeasurableSet D ∧ rim v w Λ δ ⊆ D ∧ D ⊆ expand Λ v.W ∧
        ∀ᶠ η in 𝓝[>] (0:ℝ), Overshoots d₀ D E R η

theorem EdgeDirection.excess (g : EdgeDirection v E)
    (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (r : Measurement dc) (p : ∀ i, 0 ≤ α i) :
    Excess d₀ E := by
  intro δ₀ hp
  obtain ⟨δ,y,c⟩ := cold_strip d₀
  obtain ⟨U,o,n,h,j⟩ := g.detect d₀ (Sensor.permittivity d₀) (lt_min hp y)
  have s : U ⊆ rim v w Λ δ₀ :=
    fun z hz => ⟨(h hz).1,(h hz).2.trans (min_le_left ..)⟩
  have b : U ⊆ rim v w Λ δ :=
    fun z hz => ⟨(h hz).1,(h hz).2.trans (min_le_right ..)⟩
  have i := counterflow d₀ r p o n j
  refine ⟨U,o,n,s,?_⟩
  filter_upwards [i.excess] with R k
  filter_upwards [(shrink d₀ o.measurableSet E (affine d₀ R 0)).eventually
    (gt_mem_nhds k)] with d l
  have m := o.measurableSet.union (measurable_rim (d:=d₀) d)
  have t := union_subset (s.trans (rim_inside d₀ δ₀)) (rim_inside d₀ d)
  exact ⟨m,subset_union_right,t,
    overshoot d₀ subset_union_left o (fun _ a => c _ (a.trans b)) m t l⟩

theorem excess (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (r : Measurement dc) (p : ∀ i, 0 ≤ α i) :
    ∃ E : Space, ‖E‖ = 1 ∧ Excess d₀ E := by
  obtain ⟨E,g⟩ := edge_direction u
  exact ⟨E,g.unit,g.excess d₀ r p⟩

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
