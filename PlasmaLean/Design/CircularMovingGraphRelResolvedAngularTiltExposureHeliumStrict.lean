/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumFuel

/-! # Strict signed contribution of an open set of incident pairs -/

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


namespace Exposure


namespace Helium
open LaunchStress
open Bath (Direction)
open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open Rel.Collision (Incident)
variable {i : Incident} {p q j : Space} {o : Direction} {a : ℝ}
variable {f : ℝ → ℝ}

variable {D T g : Space → ℝ} {P : Parameters}

theorem backward (h : ‖p‖ = 27000) : ∃ o : Direction, kinetic (Local.alpha (p,p) o) < 1950 := by
  let o : Direction := ⟨(-(27000:ℝ)⁻¹) • p,mem_sphere_zero_iff_norm.mpr
    (by rw [norm_smul,h]; norm_num)⟩
  refine ⟨o,sample_low h ?_⟩
  change ⟪p,(-(27000:ℝ)⁻¹) • p⟫ = _
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,h]
  norm_num

theorem fixed_cont {out : Space × Space → Direction → Space}
    (h : Continuous (Function.uncurry out)) (o : Direction) :
    Continuous (fun z : Space × Space => kinetic (out z o)) :=
  kinetic_continuous.comp (h.comp (show Continuous (fun z : Space × Space => (z,o))
    from continuous_id.prodMk continuous_const))

theorem Fuel.strict (a : Fuel D T g j) (h : 0 < P.q) :
    (∫ z, signed P D T j lowBand z ∂incidentVolume) < 0 := by
  obtain ⟨i,e⟩ := a.reduction lowBand_weight P
  rw [e]
  obtain ⟨p,k,u,b,c⟩ := a.sample
  obtain ⟨o,m⟩ := backward k
  have y := sample_rate (show 0 < P.c by linarith only [P.hc.1]) k
  let z := (p,p)
  refine negative_open i (a.reduced_nonpos lowBand_weight P) (x:=z) ?_ ?_
  · intro U i
    exact Measure.measure_pos_of_nonempty_interior _ ⟨z,mem_interior_iff_mem_nhds.mpr i⟩
  have d : Continuous (fun z : Space × Space => ⟪z.2,j⟫) :=
    continuous_snd.inner continuous_const
  have t := fixed_cont (out:=Local.alpha) products_continuous.1 o
  filter_upwards [((accepted_smooth P.c).continuous.continuousAt (x:=z)).eventually
      (lt_mem_nhds y),
    (t.continuousAt (x:=z)).eventually (gt_mem_nhds m),
    (d.continuousAt (x:=z)).eventually (isOpen_ne.mem_nhds u),
    ((a.tCont.comp continuous_snd).continuousAt (x:=z)).eventually (lt_mem_nhds b),
    ((a.gCont.comp continuous_fst).continuousAt (x:=z)).eventually (lt_mem_nhds c)]
    with v n s w e₁ e₂
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (mul_pos h n) e₂) e₁)
    (paired_strict (show accepted P.c (v.1,v.2) ≠ 0 from n.ne') w (o:=o) s)

end Helium
end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
