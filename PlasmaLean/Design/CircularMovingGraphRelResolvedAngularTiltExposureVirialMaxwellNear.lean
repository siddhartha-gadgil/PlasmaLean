/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialMaxwellScale

/-! # Uniform small-time free Maxwell action on a compact current profile -/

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


open Velocity LaunchStress
open Rel.Transfer Rel.Kernel.Local.Reaction
open Bath (Turn)
variable {i : Fin 6} {p : Space} {f : Space → ℝ} {H : Species.Phase → ℝ}

variable {G : ℝ → MaxwellGroup.State}

theorem near_profile (c : ContinuousOn G (Icc 0 s)) (p : 0 < δ) :
    ∀ᶠ y : ℝ in atTop, ∀ t ∈ Ioc 0 (s/y),
      ‖free (s/y-t) (G (y*t)) - G (y*t)‖ ≤ δ := by
  have k := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod (isCompact_Icc.image_of_continuousOn c)
  obtain ⟨e,pe,j⟩ := Metric.uniformContinuousOn_iff.mp
    (k.uniformContinuousOn_of_continuous free_joint.continuousOn) δ p
  have lim := (tendsto_const_nhds (x:=s)).div_atTop
    (tendsto_id : Tendsto (fun y:ℝ => y) atTop atTop)
  filter_upwards [eventually_gt_atTop (0:ℝ),lim.eventually (gt_mem_nhds (lt_min pe zero_lt_one))]
    with y u h t ht
  have q : s/y < min e 1 := h
  have a : 0 ≤ s/y-t := sub_nonneg.mpr ht.2
  have m : G (y*t) ∈ G '' Icc 0 s := ⟨y*t,profile_maps s u (Ioc_subset_Icc_self ht),rfl⟩
  have b := j (s/y-t,G (y*t)) ⟨⟨a,by linarith [(lt_min_iff.mp q).2,ht.1]⟩,m⟩
    (0,G (y*t)) ⟨⟨le_rfl,zero_le_one⟩,m⟩ (by
      rw [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg a,dist_self,max_eq_left a]
      exact (sub_lt_self _ ht.1).trans (lt_min_iff.mp q).1)
  simpa only [free_zero,dist_eq_norm] using b.le

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
