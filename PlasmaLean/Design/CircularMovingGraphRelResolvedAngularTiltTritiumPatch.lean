/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumOpposition
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumEdgeDense

/-! # Testing a strict regional energy lower bound with a smooth observation -/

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

theorem local_reader (ha : MemLp a 2 volume) (u : IsOpen U) (k : tsupport a ⊆ U)
    (E : Space) (A : MaxwellGroup.State) :
    reader a E A = ⟪(ha.restrict U).toLp a,Sensor.probe U E A⟫ := by
  rw [reader_apply ha,L2.inner_def,Relaxation.support_integral u.measurableSet]
  · apply integral_congr_ae
    filter_upwards [(ha.restrict U).coeFn_toLp,probe_ae U E A] with z x y
    rw [x,y,Real.inner_apply]
    rfl
  intro z hz
  rw [image_eq_zero_of_notMem_tsupport (show z ∉ tsupport a from fun q => hz (k q)),zero_mul]

theorem local_witness {x : Lp ℝ 2 (volume.restrict U)}
    (u : IsOpen U) (p : 0 ≤ K) (q : K < ‖x‖) :
    ∃ a : Space → ℝ, ∃ ca : ContDiff ℝ ∞ a, ∃ ka : HasCompactSupport a,
      tsupport a ⊆ U ∧
      let z := ((value_mem ca.continuous ka).restrict U).toLp a
      K*‖z‖ < ⟪z,x⟫ := by
  let V := {z : Lp ℝ 2 (volume.restrict U) | K * ‖z‖ < ⟪z,x⟫}
  have o : IsOpen V := isOpen_lt (continuous_const.mul continuous_norm)
    (continuous_id.inner continuous_const)
  have z : x ∈ V := by
    change K * ‖x‖ < ⟪x,x⟫
    rw [real_inner_self_eq_norm_sq,sq]
    exact mul_lt_mul_of_pos_right q (p.trans_lt q)
  obtain ⟨ε,j,d⟩ := Metric.isOpen_iff.mp o x z
  obtain ⟨a,ca,ka,k,l⟩ := test_dense u x (Lp.memLp x) (half_pos j)
  let m := (value_mem ca.continuous ka).restrict U
  refine ⟨a,ca,ka,k,d ?_⟩
  rw [mem_ball,dist_eq_norm]
  have e : m.toLp a - x = (m.sub (Lp.memLp x)).toLp _ := by
    rw [MemLp.toLp_sub,Lp.toLp_coeFn x (Lp.memLp x)]
    exact Lp.memLp x
  rw [e,Lp.norm_toLp]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top l).trans_lt
    ((ENNReal.toReal_ofReal (half_pos j).le).trans_lt (half_lt_self j))

theorem patch_lower {Z : ℝ → MaxwellGroup.State} {Y : MaxwellGroup.State}
    (u : IsOpen U) (p : 0 ≤ K) (q : K < ‖Sensor.probe U E Y‖)
    (h : ∀ a, ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ U →
      Tendsto (fun t => reader a E (Z t)) (𝓝[>] 0) (𝓝 (reader a E Y))) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), K < ‖Sensor.probe U E (Z t)‖ := by
  obtain ⟨a,ca,ka,k,w⟩ := local_witness u p q
  have m := value_mem ca.continuous ka
  have v := h a ca ka k
  simp only [local_reader m u k] at v
  filter_upwards [v.eventually (lt_mem_nhds w)] with t j
  let y := (m.restrict U).toLp a
  have s : K * ‖y‖ < ⟪y,Sensor.probe U E (Z t)⟫ := j
  by_contra! f
  exact s.not_ge (((Real.le_norm_self _).trans (norm_inner_le_norm ..)).trans
    ((mul_le_mul_of_nonneg_left f (norm_nonneg y)).trans_eq (mul_comm _ _)))

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
