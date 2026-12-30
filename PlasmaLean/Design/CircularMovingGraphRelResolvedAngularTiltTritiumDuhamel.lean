/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumDelay

/-! # Exact dual formula for electric differences -/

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
open Relaxation Conduction.Transit.Heat Sample Transport Rel.Average
open Rel.Transfer Rel.Kernel.Local.Reaction
variable {a h g : Space → ℝ} {i : Fin 6}

variable {β' : Fin 6 → ℝ} {dd : BalancedPulse b W S w Λ L F hi (fun i z => β' i/z^3)}
  {r : Measurement dc} {r' : Measurement dd} {U : Set Space} {H : Species.Phase → ℝ}

variable {G G' : Space → Space → ℝ} {C R : ℝ}

variable {σ : ℝ}

variable {θ : ℝ → Fin 6 → ℝ}
    {device : ∀ t : ℝ, BalancedPulse b W S w Λ L F hi (fun i z => θ t i/z^3)}

def shifted (ψ : MaxwellGroup.State →L[ℝ] ℝ) (I : ℝ → MaxwellGroup.State) (t : ℝ) :=
  2/t^2 * ∫ s in Ioc 0 t, ψ (free (t-s) (I s))

theorem delay_int (ψ : MaxwellGroup.State →L[ℝ] ℝ) (h : Integrable I) (p : 0 ≤ t) :
    IntegrableOn (fun s => ψ (free (t-s) (I s))) (Ioc 0 t) := by
  have b := (intervalIntegrable_iff_integrableOn_Ioc_of_le p).mp
    (back_int h.intervalIntegrable)
  simp only [sub_eq_add_neg,MaxwellGroup.group]
  exact ψ.integrable_comp ((free t).toContinuousLinearMap.integrable_comp b)

theorem delayed (ψ : MaxwellGroup.State →L[ℝ] ℝ) (h : Integrable I) (p : 0 ≤ t) :
    ψ ((-2:ℝ) • ((t^2)⁻¹ • forced 0 (fun s => -I s) t)) = shifted ψ I t := by
  have b := (intervalIntegrable_iff_integrableOn_Ioc_of_le p).mp
    (back_int h.intervalIntegrable)
  rw [map_smul,map_smul,forced,interaction,zero_add,intervalIntegral.integral_of_le p]
  simp only [map_neg,integral_neg,smul_eq_mul]
  change -2 * ((t ^ 2)⁻¹ * -ψ ((free t).toContinuousLinearMap (∫ s in Ioc 0 t,
    free (-s) (I s)))) = _
  rw [← (free t).toContinuousLinearMap.integral_comp_comm b,
    ← ψ.integral_comp_comm ((free t).toContinuousLinearMap.integrable_comp b)]
  simp only [shifted,LinearIsometry.coe_toContinuousLinearMap,← MaxwellGroup.group,
    sub_eq_add_neg]
  ring

theorem electric_pair (ha : MemLp a 2 volume) (E : Space)
    (d : BalancedPulse b W S w Λ L F hi rate)
    (d' : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)) (p : 0 ≤ t) :
    reader a E (normalizedElectric d t) - reader a E (normalizedElectric d' t) =
      shifted (reader a E) (fun s => d.evolution.J s - d'.evolution.J s) t := by
  have i := d.evolution.whole.timeInt
  have i' := d'.evolution.whole.timeInt
  have m := forced_difference (u:=field v d.width d.length) (v:=field v d'.width d'.length)
    (t:=t) (g:=fun s => -d.evolution.J s) (j:=fun s => -d'.evolution.J s)
    i.neg.intervalIntegrable i'.neg.intervalIntegrable
  rw [sub_self] at m
  rw [normalizedElectric,normalizedElectric,reader_project ha,reader_project ha,← map_sub]
  simp only [normalizedChange,← smul_sub,sub_sub_sub_cancel_right,m,← neg_sub']
  exact delayed _ (i.sub i') p

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
