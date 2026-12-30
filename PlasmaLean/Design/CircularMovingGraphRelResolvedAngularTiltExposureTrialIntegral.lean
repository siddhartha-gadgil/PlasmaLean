/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTrialRegular
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTrialPairing

/-! # The backward weight recovers the endpoint from its derivative -/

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
variable {r : ℝ}

theorem change_mem (h : Profile X) (p : 0 < r) (s t : ℝ) :
    MemLp (change r s X t) 2 Species.ν := by
  obtain ⟨D,c,e⟩ := support_change h r s
  exact ((change_cont h p s).comp (continuous_const (y:=t) |>.prodMk
    continuous_id)).memLp_of_hasCompactSupport (HasCompactSupport.intro c (e t))

theorem change_integrable (h : Profile X) (p : 0 < r) (s : ℝ) :
    Integrable (fun u => pack (change r s X u)) (volume.restrict (Ioc 0 s)) := by
  obtain ⟨D,c,e⟩ := support_change h r s
  exact (pack_joint (change_cont h p s) c e).integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem integrate_change (h : Trial X) (p : 0 < r) (u : 0 ≤ s) :
    (∫ t in Ioc 0 s, pack (change r s X t)) = pack (X s) := by
  obtain ⟨D,c,e⟩ := support_change h.toProfile r s
  have b := change_cont h.toProfile p s
  apply ext_inner_left ℝ
  intro W
  rw [← integral_inner (change_integrable h.toProfile p s),
    pair_pack _ (profile_mem h.toProfile s)]
  refine Eq.trans ?_ ((integral_integral_swap (integrable_pair W b c e s)).trans ?_)
  · exact integral_congr_ae (ae_of_all _ fun t => pair_pack W (change_mem h.toProfile p s t))
  apply integral_congr_ae
  filter_upwards with z
  have a : Continuous (fun t => change r s X t z) := b.comp
    (continuous_id.prodMk continuous_const)
  rw [integral_const_mul,← intervalIntegral.integral_of_le u,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => tilted_deriv h.toProfile r s t z) (a.intervalIntegrable 0 s)]
  simp [tilted,tilt,h.init]

end Trial

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
