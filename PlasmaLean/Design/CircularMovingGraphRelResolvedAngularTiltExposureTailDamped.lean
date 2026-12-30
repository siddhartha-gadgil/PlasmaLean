/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureKernel

/-! # Remainder of the integral of an exponentially decaying current -/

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

structure Decaying (f : ℝ → H) (a C : ℝ) : Prop where
  positive : 0 < a
  nonneg : 0 ≤ C
  measurable : AEStronglyMeasurable f (volume.restrict (Ioi 0))
  bound : ∀ t ≥ 0, ‖f t‖ ≤ C * Real.exp (-a*t)

omit [NormedSpace ℝ H] in
theorem Decaying.integrable (h : Decaying f a C) : IntegrableOn f (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h.positive) 0).const_mul C).mono'
    h.measurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t b
  exact h.bound t (le_of_lt b)

theorem Decaying.remainder (h : Decaying f a C) (u : 0 ≤ s) :
    ‖(∫ t in Ioc 0 s, f t) - ∫ t in Ioi 0, f t‖ ≤ C/a * Real.exp (-a*s) := by
  have m := h.integrable.mono_set (show Ioc 0 s ⊆ Ioi 0 from fun _ w => w.1)
  have n := h.integrable.mono_set (Ioi_subset_Ioi u)
  have e : (∫ t in Ioc 0 s, f t) + (∫ t in Ioi s, f t) = ∫ t in Ioi 0, f t := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi m n,Ioc_union_Ioi_eq_Ioi u]
  rw [← e,← sub_sub,sub_self,zero_sub,norm_neg]
  have p := neg_lt_zero.mpr h.positive
  refine (norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi p s).const_mul C) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t v
    exact h.bound t (u.trans (le_of_lt v))
  rw [integral_const_mul,integral_exp_mul_Ioi p]
  ring

structure Damped (fast : ℝ → P →L[ℝ] H) (G : ℝ → P) (X : P) (a A B : ℝ) : Prop where
  pos : 0 < a
  kernel : 0 ≤ A
  price : 0 ≤ B
  source : ContinuousOn G (Ici 0)
  strong : ∀ y, ContinuousOn (fun t => fast t y) (Ici 0)
  limit : ∀ t ≥ 0, ‖G t-X‖ ≤ B*Real.exp (-a*t)
  bound : ∀ t ≥ 0, ‖fast t‖ ≤ A*Real.exp (-a*t)

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
