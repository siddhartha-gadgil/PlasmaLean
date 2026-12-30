/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumPrefix

/-! # Removing the low-momentum gate in the comparison -/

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

theorem window_image (P : Relaxation.Window) (i : Fin 6) (E : Space) :
    ∃ g, Image (P.component 0 (masses i) E) g ∧ Continuous g ∧ HasCompactSupport g := by
  let f := P.component 0 (masses i) E - P.component 1 (masses i) E
  have c : Continuous f := (P.component_smooth 0 (masses_pos i) E).continuous.sub
    (P.component_smooth 1 (masses_pos i) E).continuous
  have k : HasCompactSupport f := (P.component_compact ..).sub (P.component_compact ..)
  refine ⟨fun v => -P.strength 1 * f v,fun v => P.angular 1 0 (masses i) E v,
    continuous_const.mul c,HasCompactSupport.intro k.isCompact ?_⟩
  intro v hv
  rw [image_eq_zero_of_notMem_tsupport hv,mul_zero]

theorem close_window (L : ℝ) (i : Fin 6) (E : Space) {η : ℝ} (p : 0 < η) :
    ∃ P : Relaxation.Window, ∀ z, ‖z‖ ≤ L →
      ‖(velocity L i E - P.component 0 (masses i) E) z‖ ≤ η := by
  let C := (masses i)⁻¹ * ‖E‖
  have m := masses_pos i
  have pc : 0 ≤ C := by unfold C; positivity
  let y := η/(2*(C+1))
  have j : 0 < y := by unfold y; positivity
  let P : Relaxation.Window := ⟨y,max L (2*y+1),j,
    (lt_add_one (2*y)).trans_le (le_max_right ..)⟩
  refine ⟨P,?_⟩
  intro z hz
  have z' : ‖z‖ ≤ |L| + 1 := hz.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have q : ‖z‖^2 ∈ closedBall (0:ℝ) (high L).rIn := by
    rw [mem_closedBall_zero_iff,Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) z' 2
  rw [Pi.sub_apply,velocity,(high L).one_of_mem_closedBall q,one_mul,Relaxation.Window.component,
    Relaxation.Window.weight,pow_zero,mul_one]
  by_cases k : 2*P.a ≤ ‖z‖
  · rw [P.full k (hz.trans (le_max_left ..)),one_mul,sub_self,norm_zero]
    exact p.le
  rw [← one_sub_mul,norm_mul]
  have b := P.gate_bounds z
  have z₁ : ‖1-P.gate z‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr b.2)]
    exact sub_le_self _ b.1
  refine (mul_le_of_le_one_left (norm_nonneg _) z₁).trans
    ((norm_inner_le_norm ..).trans ?_)
  refine (mul_le_mul_of_nonneg_right (Retarded.Tilt.Scale.speed_size m z)
    (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  change ‖z‖ * C ≤ η
  have d : 2*y * (C+1) = η := by unfold y; field_simp
  exact (mul_le_mul (le_of_not_ge k) (le_add_of_nonneg_right zero_le_one)
    pc (by positivity)).trans_eq d

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
