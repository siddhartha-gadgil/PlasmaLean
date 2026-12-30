/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureCylinder

/-! # Continuity of compact phase profiles in the Hilbert norm -/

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


variable {X Y : ℝ → Species.Phase → ℝ} {y T η : ℝ}

theorem pack_joint (a : Continuous (Function.uncurry X))
    {D : Set Species.Phase} (c : IsCompact D) (e : ∀ s z, z ∉ D → X s z = 0) :
    Continuous (fun s => pack (X s)) := by
  have h (s : ℝ) : MemLp (X s) 2 Species.ν :=
    (a.comp (continuous_const (y:=s) |>.prodMk continuous_id)).memLp_of_hasCompactSupport
      (HasCompactSupport.intro c (e s))
  apply continuous_iff_continuousAt.mpr
  intro s
  obtain ⟨C,j⟩ := ((isCompact_closedBall s 1).prod c).exists_bound_of_continuousOn
    a.continuousOn
  have b : MemLp (D.indicator (fun _ => C+C)) 2 Species.ν :=
    memLp_indicator_const _ c.measurableSet.nullMeasurableSet _ (Or.inr c.measure_lt_top.ne)
  have l : Tendsto (fun t => eLpNorm (X t - X s) 2 Species.ν) (𝓝 s) (𝓝 0) := by
    refine strong_zero b (Eventually.of_forall fun t =>
      ((h t).sub (h s)).aestronglyMeasurable) ?_ ?_
    · filter_upwards [closedBall_mem_nhds s zero_lt_one] with t ht
      filter_upwards with z
      rw [Pi.sub_apply]
      by_cases d : z ∈ D
      · rw [indicator_of_mem d,← Real.norm_eq_abs]
        exact (norm_sub_le ..).trans (add_le_add (j (t,z) ⟨ht,d⟩)
          (j (s,z) ⟨mem_closedBall_self zero_le_one,d⟩))
      simp [d,e t z d,e s z d]
    filter_upwards with z
    have v : Continuous (fun t => X t z) := a.comp (continuous_id.prodMk continuous_const)
    simpa only [Pi.sub_apply,sub_self] using (v.tendsto s).sub_const (X s z)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp_rw [fun t => pack_sub (h t) (h s),fun t => size_pack ((h t).sub (h s)),Angular.size]
  simpa only [Function.comp_def,ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp l

theorem Profile.strong (h : Profile X) : Continuous (fun s => pack (X s)) := by
  obtain ⟨R,_,y⟩ := h.cylinder
  exact pack_joint h.cont (cylinder_compact R R) fun s z e => (y s z e).1


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
