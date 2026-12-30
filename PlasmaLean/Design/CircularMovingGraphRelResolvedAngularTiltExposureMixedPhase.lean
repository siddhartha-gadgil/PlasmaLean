/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedRuns
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedMeasured
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSlices

/-! # Passage from trials to weak slice representatives -/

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


namespace Mixed

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
  {X : ℝ → Species.Phase → ℝ} {y T η γ R : ℝ} {Q : ℝ → ℝ}

open Discrepancy.Comparison
theorem phase_scaled (R : ℝ) (k : Budget b L hi K) (p : 0 ≤ K) (e : 0 < η)
    (u : 0 < T) :
    ∀ᶠ y : ℝ in atTop, ∀ {Q : ℝ → ℝ} {α}, Band R Q y α →
      ∀ {X}, Plan d₀ (T+1) η y α X → ∀ d : BalancedPulse b W S w Λ L F hi (clock α),
      ∀ r : Measurement d, ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) (T/y)),
    Angular.Bound (y • (realized (α:=α) r 0 t - moving d₀ α t) - X (y*t))
      (((T+1) * charge K + 2) * η) := by
  have l : Tendsto (fun y : ℝ => T/y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    tendsto_id
  filter_upwards [compare_all d₀ R T k p e,
    l.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 10))] with y a b Q α g X h d r
  have j : Ioc (0:ℝ) (T/y) ⊆ Ioc 0 10 := Ioc_subset_Ioc_right b.le
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset j (weak_representatives r)] with t ht w
  have i := j ht
  have z := all_runs d i
  erw [realized,dite_eq_left w]
  refine lower_quotient (t:=y) w.choose_spec.1 ?_ (h.profile.test _).mem
    (Eventually.of_forall fun n => (z (d.evolution.z n)).1) w.choose_spec.2.2 ?_
    (d.evolution.sample.mono.tendsto_atTop.eventually (a g h d t ht))
  · exact angular_memLp d₀.profile.data (cubic_measurable _) (cubic_nonneg g.pos)
      2 ht.1.le
  unfold charge
  positivity

end Mixed


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
