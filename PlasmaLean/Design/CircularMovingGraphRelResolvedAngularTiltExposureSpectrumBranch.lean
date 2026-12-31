/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumCutoff

/-! # The compact connected set of large-exposure Maxwell velocities -/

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
namespace Spectrum

namespace Timing
open Onset.Relaxation Sensor
variable {α : Fin 6 → ℝ} {Y : ℝ → ℝ} {a c C r R σ η U E : ℝ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H} {G : ℝ}
  {d₀ : BalancedPulse b W S w Λ L F hi rate}
variable {j g : ℝ} {m : ℝ → ℝ}


def branch (d : BalancedPulse b W S w Λ L F hi rate) (i : Fin 6) :=
  insert (Relaxation.share d.profile.data i)
    (Relaxation.average d.profile.data i '' Ici 0)

/-- At least one active mode reaches saturation. The other may keep any
finite exposure, zero included, or saturate as well. -/
def limitSet (d : BalancedPulse b W S w Λ L F hi rate) :=
  ((fun A => A + Relaxation.share d.profile.data 2) '' branch d 0) ∪
    ((fun A => Relaxation.share d.profile.data 0 + A) '' branch d 2)

theorem branch_compact (d : BalancedPulse b W S w Λ L F hi rate) (i : Fin 6) :
    IsCompact (branch d i) := by
  have c : Continuous ((Relaxation.average d.profile.data i) ∘ (norm : ℝ → ℝ)) :=
    (average_cont _ _).comp_continuous continuous_norm (fun _ => norm_nonneg _)
  have z := ((average_full d.profile.data i).comp
    tendsto_norm_cocompact_atTop).isCompact_insert_range_of_cocompact c
  rw [range_comp,show Set.range (norm : ℝ → ℝ) = Ici 0 from ?_] at z
  · exact z
  ext x
  exact ⟨by rintro ⟨y,rfl⟩;exact norm_nonneg _,
    fun p => ⟨x,Real.norm_of_nonneg p⟩⟩

theorem branch_connected (d : BalancedPulse b W S w Λ L F hi rate) (i : Fin 6) :
    IsPreconnected (branch d i) := by
  apply (isPreconnected_Ici.image _ (average_cont d.profile.data i)).subset_closure
    (subset_insert ..)
  refine insert_subset ?_ subset_closure
  apply mem_closure_of_tendsto (average_full d.profile.data i)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s u
  exact ⟨s,u,rfl⟩

theorem limit_compact (d : BalancedPulse b W S w Λ L F hi rate) :
    IsCompact (limitSet d) :=
  ((branch_compact d 0).image (continuous_id'.add continuous_const)).union
    ((branch_compact d 2).image (continuous_const.add continuous_id'))

theorem limit_connected (d : BalancedPulse b W S w Λ L F hi rate) :
    IsPreconnected (limitSet d) :=
  IsPreconnected.union (current₀ d) ⟨_,mem_insert ..,Relaxation.launch_current d⟩
    ⟨_,mem_insert ..,Relaxation.launch_current d⟩
    ((branch_connected d 0).image _ (continuous_id'.add continuous_const).continuousOn)
    ((branch_connected d 2).image _ (continuous_const.add continuous_id').continuousOn)

theorem current_mem (d : BalancedPulse b W S w Λ L F hi rate) :
    current₀ d ∈ limitSet d :=
  .inl ⟨_,mem_insert ..,Relaxation.launch_current d⟩

theorem share_mem (d : BalancedPulse b W S w Λ L F hi rate) {i : Fin 6} (r : i = 0 ∨ i = 2) :
    Relaxation.share d.profile.data i ∈ limitSet d := by
  have k (i) : (0:MaxwellGroup.State) ∈ branch d i :=
    .inr ⟨0,le_rfl,Relaxation.average_zero ..⟩
  rcases r with rfl|rfl
  · exact .inr ⟨_,k 2,add_zero _⟩
  exact .inl ⟨_,k 0,zero_add _⟩

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
