/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTailInterpolation

/-! # Strong continuity of the actual collisional and transport forcing -/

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

variable (d : BalancedPulse b W S w Λ L F hi rate)

theorem packed_cost :
    ∃ k ≥ (0:ℝ), ∀ {f g : Species.Phase → ℝ}, Input L f → Input L g →
      ‖pack (scattering d f) - pack (scattering d g)‖ ≤ k * ‖pack f - pack g‖ := by
  obtain ⟨k,p,u⟩ := cost_scattering d
  refine ⟨k,p,?_⟩
  intro f g h i
  rw [pack_sub (scattering_mem d h) (scattering_mem d i),size_pack (u h i).mem,
    pack_sub h.test.mem i.test.mem,size_pack (h.test.mem.sub i.test.mem)]
  exact (u h i).le

theorem continuous_orbit {f : ℝ → PhaseHilbert} {X : PhaseHilbert}
    (e : ∀ s ≥ 0, f s - X = attenuation L (3*s) (f 0-X)) :
    ContinuousOn f (Ici 0) := by
  have h := (attenuation_cont L (f 0-X)).comp
    (show ContinuousOn (fun s : ℝ => 3*s) (Ici 0) from
      (continuous_const.mul continuous_id').continuousOn)
    (fun _ m => mul_nonneg (by norm_num) m)
  exact (h.add (continuousOn_const (c:=X))).congr fun t u =>
    sub_eq_iff_eq_add.mp (e t u)

theorem scattering_cont :
    ContinuousOn (fun t => pack (scattering d (orbit d t))) (Ici 0) := by
  obtain ⟨k,_,u⟩ := packed_cost d
  have v : ContinuousOn (fun t => pack (orbit d t)) (Ici 0) :=
    continuous_orbit fun _ e => phase_eq d e
  intro t ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have q := (tendsto_iff_norm_sub_tendsto_zero.mp (v t ht)).const_mul k
  rw [mul_zero] at q
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ q
  filter_upwards [self_mem_nhdsWithin] with s m
  exact u (orbit_input d m) (orbit_input d ht)

theorem source_eq (u : 0 ≤ s) :
    source d s = pack (scattering d (orbit d s)) - streamOrbit d s :=
  (pack_sub (scattering_mem d (orbit_input d u)) (transport_mem d (orbit_input d u))).symm

theorem finalSource_eq :
    finalSource d = pack (scattering d (resting d)) - streamEnd d :=
  (pack_sub (scattering_mem d (resting_input d)) (transport_mem d (resting_input d))).symm

theorem source_cont : ContinuousOn (source d) (Ici 0) := by
  have h : ContinuousOn (streamOrbit d) (Ici 0) :=
    continuous_orbit fun _ e => stream_eq d e
  exact ((scattering_cont d).sub h).congr fun _ e => source_eq d e

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
