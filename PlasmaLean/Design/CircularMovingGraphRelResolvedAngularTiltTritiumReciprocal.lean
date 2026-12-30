/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumJoint

/-! # A sharp rate law for the initial quartic interval -/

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

variable {η : ℝ} {m : ℝ → ℝ}

theorem Threshold.reciprocal (j : Threshold d D E α η) (h : Polarized d m C)
    (u : ‖E‖ = 1) (pδ : 0 < δ) (q : η ∈ Ioo (0:ℝ) 1)
    (p : ∀ i, 0 ≤ α i) (e : α 2 = 0)
    (z : MeasurableSet D) (l : rim v w Λ δ ⊆ D) (i : D ⊆ expand Λ v.W) :
    Reciprocal d D E α δ η := by
  obtain ⟨K,k,σ,b,v⟩ := j.late
  obtain ⟨c,s,o⟩ := common_fit h pδ q p
  refine ⟨c,s,K,k,σ,b,?_⟩
  filter_upwards [v,o] with y w f
  refine ⟨w.1,?_⟩
  intro d' r H Y
  refine ⟨?_,f d' r,?_,w.2 d' r⟩
  · have n := h.positive _ pδ
    have m := p 0
    exact lt_of_lt_of_le (by positivity) (h.bounds _ pδ D l E u _ m _ (le_refl 0)).1
  have g := (f d' r).2 D z l i E u
  rw [show rates α y 2 = 0 from e] at g
  exact g

def SharpInterval (d₀ : BalancedPulse b W S w Λ L F hi rate) (E : Space) : Prop :=
  ∀ δ₀ > (0:ℝ), ∃ U : Set Space, IsOpen U ∧ U.Nonempty ∧ U ⊆ rim v w Λ δ₀ ∧
  ∀ᶠ R : ℝ in atTop, 0 < R ∧ ∀ᶠ δ in 𝓝[>] (0:ℝ),
    let D := U ∪ rim v w Λ δ
    0 < δ ∧ MeasurableSet D ∧ rim v w Λ δ ⊆ D ∧ D ⊆ expand Λ v.W ∧
    ∀ᶠ η in 𝓝[>] (0:ℝ), η ∈ Ioo (0:ℝ) 1 ∧ ∀ α : Fin 6 → ℝ,
      (∀ i, 0 ≤ α i) → α 0 = R → α 2 = 0 → Reciprocal d₀ D E α δ η

theorem EdgeDirection.sharp (g : EdgeDirection v E) (h : Polarized d m C)
    (a : AllRates d) : SharpInterval d E := by
  let α := fun _ : Fin 6 => (0:ℝ)
  have p : ∀ i, 0 ≤ α i := fun _ => le_rfl
  obtain ⟨dc,⟨r⟩⟩ := a α p
  intro δ₀ y
  obtain ⟨U,j,l,s,k⟩ := g.excess d r p δ₀ y
  refine ⟨U,j,l,s,?_⟩
  filter_upwards [k,eventually_gt_atTop 0] with R b w₁
  refine ⟨w₁,?_⟩
  filter_upwards [b,self_mem_nhdsWithin] with δ q pd
  obtain ⟨z,n,i,f⟩ := q
  refine ⟨pd,z,n,i,?_⟩
  filter_upwards [f,Ioo_mem_nhdsGT zero_lt_one] with η j q
  refine ⟨q,?_⟩
  intro α p m e
  exact (j.threshold a p e m).reciprocal h g.unit pd q p e z n i

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
