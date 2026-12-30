/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTailDamped

/-! # Exponential bounds on the separated kernels -/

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

variable {P H : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {slow : P →L[ℝ] H} {fast : ℝ → P →L[ℝ] H} {G : ℝ → P} {X : P}
  {a A B : ℝ}
  {f : ℝ → H} {C : ℝ}

variable (h : Damped fast G X a A B)

include h

theorem Damped.fast_tail :
    Decaying (fun t => fast t X) a (A*‖X‖) := by
  refine ⟨h.pos,mul_nonneg h.kernel (norm_nonneg _),
    ((h.strong X).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi,?_⟩
  intro t e
  exact ((fast t).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (h.bound t e)
    (norm_nonneg _)).trans_eq (mul_right_comm ..))

theorem Damped.slow_tail (slow : P →L[ℝ] H) :
    Decaying (fun t => slow (G t-X)) a (‖slow‖*B) := by
  have c := slow.continuous.comp_continuousOn (h.source.sub (continuousOn_const (c:=X)))
  refine ⟨h.pos,mul_nonneg (norm_nonneg _) h.price,
    (c.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi,?_⟩
  intro t e
  refine (slow.le_opNorm _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.limit t e) (norm_nonneg _)

theorem Damped.cross_bound (u : 0 ≤ s) :
    ‖∫ t in Ioc 0 s, fast (s-t) (G t-X)‖ ≤ s*(A*B)*Real.exp (-a*s) := by
  have l (t : ℝ) (v : t ∈ Ioc 0 s) :
      ‖fast (s-t) (G t-X)‖ ≤ A*B*Real.exp (-a*s) := by
    refine ((fast _).le_opNorm _).trans ?_
    refine (mul_le_mul (h.bound _ (sub_nonneg.mpr v.2)) (h.limit _ v.1.le)
      (norm_nonneg _) (mul_nonneg h.kernel (Real.exp_pos _).le)).trans_eq ?_
    rw [mul_mul_mul_comm,← Real.exp_add,show -a*(s-t)+ -a*t = -a*s by ring]
  refine (norm_integral_le_of_norm_le (integrableOn_const (C:=A*B*Real.exp (-a*s))
    measure_Ioc_lt_top.ne) ((ae_restrict_mem measurableSet_Ioc).mono l)).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left u,smul_eq_mul]
  simp only [mul_assoc]

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
