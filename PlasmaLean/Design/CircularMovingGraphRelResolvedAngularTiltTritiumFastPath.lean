/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumAverage

/-! # The fast-tritium limit at bounded deuterium rate -/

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

/-- A fixed configuration, a fixed background vector of rates, and a speedup
of tritium alone. The parameter t also sets the observation time. No continuity
or measurability in this parameter is needed. -/
structure FastPath (α : Fin 6 → ℝ) (θ : ℝ → Fin 6 → ℝ) : Prop where
  pos : ∀ i, 0 ≤ α i
  zero : α 2 = 0
  nonneg : ∀ t i, 0 ≤ θ t i
  same : ∀ t i, i ≠ 1 → α i = θ t i
  fast : Tendsto (fun t => θ t 1*t^2) (𝓝[>] 0) atTop

theorem FastPath.suppressed (f : FastPath α θ)
    (r : Measurement dc) (lim : ∀ t, Measurement (device t))
    (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a) (E : Space) :
    Tendsto (fun t => scaledFlux (lim t) 1 a E t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B,p,g⟩ := flux_suppression dc r 1 E ca ka
  refine squeeze_zero_norm' ?_ (by simpa using
    (f.fast.inv_tendsto_atTop.const_mul (2*B)))
  filter_upwards [Ioc_mem_nhdsGT (show 0 < (10:ℝ) by norm_num),
    f.fast.eventually (eventually_gt_atTop (0:ℝ))] with t ht j
  have y : 0 < θ t 1 := pos_of_mul_pos_left j (sq_nonneg _)
  have m := ht.1
  rw [scaledFlux,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 2/t^2)]
  have u : θ t 1 * ‖totalFlux (lim t) 1 a E t‖ ≤ B :=
    g _ (f.nonneg t) _ (lim t) _ ⟨m.le,ht.2⟩
  field_simp
  rw [mul_comm]
  exact u

theorem FastPath.other (f : FastPath α θ)
    (r : Measurement dc) (lim : ∀ t, Measurement (device t))
    (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a) (c : Cold dc a)
    (i : Fin 6) (u : i ≠ 1) (E : Space) :
    Tendsto (fun t => scaledFlux r i a E t - scaledFlux (lim t) i a E t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨σ,j,K,_,g⟩ := good_times dc
  apply Metric.tendsto_nhds.mpr
  intro δ pd
  filter_upwards [Ioc_mem_nhdsGT j.1,flux_match dc r ca ka c σ K i |α i| (abs_nonneg _)
    E (show 0 < δ/3 by positivity)] with t ht h
  have a' : Common r (lim t) σ K i |α i| :=
    ⟨f.pos,f.nonneg t,f.zero,(f.same _ _ (by decide : (2:Fin 6) ≠ 1)).symm.trans f.zero,
      f.same _ _ u,le_rfl,j,g _ f.pos _ r,g _ (f.nonneg t) _ (lim t)⟩
  have pt := ht.1
  rw [dist_zero_right,scaledFlux,scaledFlux,← mul_sub,norm_mul,Real.norm_of_nonneg
    (by positivity : 0 ≤ 2/t^2)]
  refine (mul_le_mul_of_nonneg_left (h a') (by positivity : 0 ≤ 2/t^2)).trans_lt ?_
  field_simp
  linarith

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
