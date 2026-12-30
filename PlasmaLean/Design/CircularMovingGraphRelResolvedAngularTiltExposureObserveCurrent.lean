/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveRuns

/-! # Reconstruction of the strong current on the observation scale -/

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
theorem Path.phase_scaled (z₀ : Path a R y α) (k : Budget b L hi K) (p : 0 ≤ K) (e : 0 < η)
    (u : 0 < T) :
    ∀ᶠ i₀ in atTop,
      ∀ {X}, Plan d₀ (T+1) η (y i₀) (α i₀) X → ∀ d : BalancedPulse b W S w Λ L F hi (Mixed.clock (α i₀)),
      ∀ r : Measurement d, ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) (T/y i₀)),
    Angular.Bound (y i₀ • (realized (α:=α i₀) r 0 t - Mixed.moving d₀ (α i₀) t) - X (y i₀*t))
      (((T+1) * charge K + 2) * η) := by
  have l : Tendsto (fun i => T/y i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    z₀.high
  filter_upwards [z₀.compare_all d₀ T k p e,
    l.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 10))] with i₀ a b X h d r
  have j : Ioc (0:ℝ) (T/y i₀) ⊆ Ioc 0 10 := Ioc_subset_Ioc_right b.le
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset j (weak_representatives r)] with t ht w
  have i := j ht
  have z := all_runs d i
  erw [realized,dite_eq_left w]
  refine lower_quotient (t:=y i₀) w.choose_spec.1 ?_ (h.profile.test _).mem
    (Eventually.of_forall fun n => (z (d.evolution.z n)).1) w.choose_spec.2.2 ?_
    (d.evolution.sample.mono.tendsto_atTop.eventually (a h d t ht))
  · exact angular_memLp d₀.profile.data (cubic_measurable _) (cubic_nonneg (z₀.pos i₀))
      2 ht.1.le
  unfold charge
  positivity

theorem Path.current_scaled (z₀ : Path a R y α) (k : Budget b L hi K) (p : 0 ≤ K) (e : 0 < η)
    (u : 0 < T) :
    ∀ᶠ i₀ in atTop,
      ∀ {X}, Plan d₀ (T+1) η (y i₀) (α i₀) X → ∀ d : BalancedPulse b W S w Λ L F hi (Mixed.clock (α i₀)),
      Measurement d → ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) (T/y i₀)),
    ‖y i₀ • (d.evolution.J t - current₀ d) -
      (y i₀*t) • pulseSlope d₀.profile.data (α i₀) t - current (chargeUnit ε) L (pack (X (y i₀*t)))‖ ≤
      Mixed.trialCost (chargeUnit ε) L T K * η := by
  have l : Tendsto (fun i => T/y i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    z₀.high
  filter_upwards [z₀.phase_scaled d₀ k p e u,
    l.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 10))] with i₀ a b X h d r
  have j : Ioc (0:ℝ) (T/y i₀) ⊆ Ioc 0 10 := Ioc_subset_Ioc_right b.le
  filter_upwards [a h d r,ae_restrict_of_ae_restrict_of_subset j (Mixed.measured d₀ (z₀.pos i₀) (y i₀) r)]
    with t w v
  have f := current_gap (chargeUnit ε) L (h.profile.test _).mem w
  rw [v] at f
  exact f.trans_eq (by unfold Mixed.trialCost;ring)

end Observe


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
