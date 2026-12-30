/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveCorrect
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesCover

/-! # A Lipschitz estimate for the unrelaxed angular response -/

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


namespace Observe

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
  {a : Rates} {X Y : ℝ → Species.Phase → ℝ} {T η γ R : ℝ}
  {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

open Discrepancy.Comparison

def cost (a : Rates) (q L T : ℝ) := T * (‖a.restSlow q L‖ + ‖current q L‖)

theorem cost_nonneg (a : Rates) (q L : ℝ) (u : 0 ≤ T) : 0 ≤ cost a q L T := by
  unfold cost
  positivity

theorem stability (a : Rates) (q L : ℝ) {Z W : PhaseHilbert}
    (r : ‖Z-W‖ ≤ η) (p : 0 < η) (u : s ∈ Icc (0:ℝ) T) :
    ‖slope a q L Z s - slope a q L W s‖ ≤ cost a q L T * η := by
  let C := ‖a.restSlow q L‖ + ‖current q L‖
  have i := integral_ok a q L Z s
  have j := integral_ok a q L W s
  rw [slope,slope,correction,correction,← integral_sub i j]
  refine (norm_integral_le_of_norm_le
    (integrableOn_const (C:=C*η) measure_Ioc_lt_top.ne) ?_).trans ?_
  · filter_upwards with t
    rw [add_sub_add_comm,← map_sub,← map_sub]
    refine (norm_add_le ..).trans ?_
    unfold C
    rw [add_mul]
    exact add_le_add (((a.restSlow q L).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left r (norm_nonneg _)))
      (((a.restFast q L (s-t)).le_of_opNorm_le (contract a q L (s-t)) _).trans
        (mul_le_mul_of_nonneg_left r (norm_nonneg _)))
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le u.1,sub_zero,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u.2
    (show 0 ≤ C from add_nonneg (norm_nonneg _) (norm_nonneg _))) p.le

theorem approx (a : Rates) (Z : PhaseHilbert) (p : 0 < η) :
    ∃ X Y G, a.Pair X Y ∧ Profile (fun _ => G) ∧ (a.rhs X Y = fun _ => G) ∧
      Angular.Bound (⇑Z - G) η ∧ ‖Z - pack G‖ ≤ η := by
  obtain ⟨G,h,b⟩ := packet_dense (Lp.memLp Z) p
  obtain ⟨k,X,Y,v,m⟩ := (a.packet_flexible h).attain
  refine ⟨X,Y,G,v,k,m,b,?_⟩
  have j := b.congr (EventuallyEq.rfl.sub (pack_ae (k.test 0).mem).symm)
  rw [Lp.norm_def,eLpNorm_congr_ae (Lp.coeFn_sub ..)]
  exact j.le

end Observe


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
