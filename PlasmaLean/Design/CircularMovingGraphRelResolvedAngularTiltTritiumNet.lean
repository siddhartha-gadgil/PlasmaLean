/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumFastPath

/-! # Integrated total current with one fast tritium stream -/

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

def net (d : BalancedPulse b W S w Λ L F hi rate) (a : Space → ℝ) (E : Space) (t : ℝ) :=
  2/t^2 * ∫ s in Ioc 0 t, reader a E (d.evolution.J s)

theorem net_sum (r : Measurement dc) (p : ∀ i, 0 ≤ α i)
    (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a) (E : Space)
    (ht : t ∈ Icc (0:ℝ) 10) :
    net dc a E t = ∑ i, charges (chargeUnit ε) i * scaledFlux r i a E t := by
  rw [net,integrated_current r p ca ka E ht,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => mul_left_comm (2/t^2) _ _)

theorem FastPath.net_limit (f : FastPath α θ)
    (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (r : Measurement dc) (lim : ∀ t, Measurement (device t))
    (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a) (c : Cold d₀ a) (E : Space) :
    Tendsto (fun t => net dc a E t - net (device t) a E t)
      (𝓝[>] 0) (𝓝 (reader a E (isolated d₀ 1))) := by
  let Q i t := charges (chargeUnit ε) i * scaledFlux r i a E t -
    charges (chargeUnit ε) i * scaledFlux (lim t) i a E t
  let P := fun i : Fin 6 => if i = 1 then reader a E (isolated d₀ 1) else 0
  have e : ∑ i, P i = reader a E (isolated d₀ 1) := by simp [P]
  have k (i : Fin 6) (_ : i ∈ Finset.univ) : Tendsto (Q i) (𝓝[>] 0) (𝓝 (P i)) := by
    by_cases h : i = 1
    · subst i
      have j := (fixed_limit d₀ r f.pos ca ka E).sub
        ((f.suppressed r lim ca ka E).const_mul (charges (chargeUnit ε) 1))
      simpa only [Q,P,ite_true,mul_zero,sub_zero] using j
    have j := (f.other r lim ca ka c i h E).const_mul (charges (chargeUnit ε) i)
    simpa only [Q,P,ite_eq_right h,mul_zero,mul_sub] using j
  have j := tendsto_finsetSum Finset.univ k
  rw [e] at j
  refine j.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (show 0 < (10:ℝ) by norm_num)] with t ht
  have w : t ∈ Icc (0:ℝ) 10 := ⟨ht.1.le,ht.2⟩
  rw [net_sum r f.pos ca ka E w,net_sum (lim t) (f.nonneg t) ca ka E w,← Finset.sum_sub_distrib]

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
