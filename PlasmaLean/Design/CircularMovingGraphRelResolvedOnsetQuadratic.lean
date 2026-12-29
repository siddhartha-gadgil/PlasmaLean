/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetRamp

/-! # Second-order field response to a first-order current change -/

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

theorem free_smul (t s : ℝ) (U : MaxwellGroup.State) :
    free t (s • U) = s • free t U :=
  map_smul ((free t).toLinearMap.restrictScalars ℝ) s U

/-- A representative of the source with a strong one-sided expansion.
This does not impose a value on a time-null exceptional set of the
Bochner source. -/
def CurrentSlope (I : ℝ → MaxwellGroup.State) (V B : MaxwellGroup.State) : Prop :=
  ∃ U : ℝ → MaxwellGroup.State, I =ᵐ[volume.restrict (Ioc 0 10)] U ∧
    Tendsto (fun s : ℝ => s⁻¹ • (U s - V)) (𝓝[>] 0) (𝓝 B)

/-- The retarded Maxwell response has the exact half factor.
No time differentiability of the magnetic curl is required. -/
theorem retarded (i : Integrable I) (h : CurrentSlope I V B) :
    Tendsto (fun t : ℝ => (t^2)⁻¹ • forced 0 (fun s => -I s - -V) t)
      (𝓝[>] 0) (𝓝 ((2:ℝ)⁻¹ • (-B))) := by
  obtain ⟨U,z,h⟩ := h
  have a := (free_joint.continuousAt (x:=(0,-B))).tendsto.comp
    ((show Tendsto (fun s : ℝ => -s) (𝓝[>] 0) (𝓝 0) by
      simpa only [neg_zero,id_eq] using (tendsto_id.mono_left
        (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))).neg).prodMk_nhds h.neg)
  have p : Tendsto (fun s : ℝ => s⁻¹ • free (-s) (-U s - -V))
      (𝓝[>] 0) (𝓝 (-B)) := by
    simpa only [Function.comp_def,free_zero,← neg_sub',smul_neg,free_smul,map_neg] using a
  have j := integrate_ramp
    (G:=fun s => free (-s) (-I s - -V))
    (fun _ => back_int (i.neg.intervalIntegrable.sub intervalIntegrable_const))
    (z.mono fun _ e => by simp only [e]) p
  have k := (free_joint.continuousAt (x:=(0,(2:ℝ)⁻¹ • (-B)))).tendsto.comp
    ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds j)
  simpa only [Function.comp_def,id_eq,forced,interaction,zero_add,free_zero,free_smul]
    using k

theorem quadratic (d : BalancedPulse b W S w Λ L F hi rate)
    (h : CurrentSlope d.evolution.J (current₀ d) B) :
    let U := field v d.width d.length
    Tendsto (fun t : ℝ => (t^2)⁻¹ • (forced U (fun s => -d.evolution.J s) t - U))
      (𝓝[>] 0) (𝓝 ((2:ℝ)⁻¹ • (-B))) := by
  have i := d.evolution.whole.timeInt
  apply (retarded i h).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have a := forced_difference (u:=field v d.width d.length) (v:=field v d.width d.length)
    (t:=t) (g:=fun s => -d.evolution.J s) (j:=fun _ => -current₀ d)
    i.neg.intervalIntegrable intervalIntegrable_const
  rw [fixed d (le_of_lt ht),sub_self] at a
  exact congrArg ((t^2)⁻¹ • ·) a.symm

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
