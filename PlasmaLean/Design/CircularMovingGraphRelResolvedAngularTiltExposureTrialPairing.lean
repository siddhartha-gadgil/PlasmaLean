/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureStrong

/-! # Bochner integration of compactly supported continuous phase data -/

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


variable {X : ℝ → Species.Phase → ℝ}

namespace Trial
variable {D : Set Species.Phase}

theorem integrable_pair (W : PhaseHilbert)
    (a : Continuous (Function.uncurry X)) (c : IsCompact D)
    (e : ∀ s z, z ∉ D → X s z = 0) (s : ℝ) :
    Integrable (Function.uncurry fun t z => W z * X t z)
      ((volume.restrict (Ioc 0 s)).prod Species.ν) := by
  obtain ⟨M,m⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=s) |>.prod c).exists_bound_of_continuousOn
    a.continuousOn
  have b : MemLp (D.indicator (fun _ => M)) 2 Species.ν :=
    memLp_indicator_const _ c.measurableSet.nullMeasurableSet _ (Or.inr c.measure_lt_top.ne)
  have i := (integrable_const (μ:=volume.restrict (Ioc 0 s)) (1:ℝ)).mul_prod
    ((Lp.memLp W).norm.integrable_mul b)
  refine i.mono' ((Lp.aestronglyMeasurable W).comp_snd.mul a.aestronglyMeasurable) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Ioc)] with z p
  simp only [Function.uncurry,norm_mul,one_mul,Pi.mul_apply]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  by_cases h : z.2 ∈ D
  · rw [indicator_of_mem h]
    exact m z ⟨Ioc_subset_Icc_self p,h⟩
  rw [indicator_of_notMem h,e z.1 z.2 h,norm_zero]

theorem pair_pack (W : PhaseHilbert) {f : Species.Phase → ℝ} (a : MemLp f 2 Species.ν) :
    ⟪W,pack f⟫ = ∫ z, W z * f z ∂Species.ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [pack_ae a] with z p
  rw [p,Real.inner_apply,mul_comm]

end Trial

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
