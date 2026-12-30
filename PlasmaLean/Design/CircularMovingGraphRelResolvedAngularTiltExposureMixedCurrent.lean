/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedPhase
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedSublinear
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureConvergence

/-! # Current limit for all sublinear background bands -/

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
def trialCost (q L T K : ℝ) := ((T+1) * charge K + 2) * Real.sqrt (flowCost (charges q) L)

theorem trialCost_nonneg (q L : ℝ) (p : 0 ≤ K) (a : 0 ≤ T) : 0 ≤ trialCost q L T K := by
  unfold trialCost charge
  positivity

theorem current_scaled (R : ℝ) (k : Budget b L hi K) (p : 0 ≤ K) (e : 0 < η)
    (u : 0 < T) :
    ∀ᶠ y : ℝ in atTop, ∀ {Q : ℝ → ℝ} {α}, Band R Q y α →
      ∀ {X}, Plan d₀ (T+1) η y α X → ∀ d : BalancedPulse b W S w Λ L F hi (clock α),
      Measurement d → ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) (T/y)),
    ‖y • (d.evolution.J t - current₀ d) -
      (y*t) • pulseSlope d₀.profile.data α t - current (chargeUnit ε) L (pack (X (y*t)))‖ ≤
      trialCost (chargeUnit ε) L T K * η := by
  have l : Tendsto (fun y : ℝ => T/y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    tendsto_id
  filter_upwards [phase_scaled d₀ R k p e u,
    l.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 10))] with y a b Q α g X h d r
  have j : Ioc (0:ℝ) (T/y) ⊆ Ioc 0 10 := Ioc_subset_Ioc_right b.le
  filter_upwards [a g h d r,ae_restrict_of_ae_restrict_of_subset j (measured d₀ g.pos y r)]
    with t w v
  have f := current_gap (chargeUnit ε) L (h.profile.test _).mem w
  rw [v] at f
  exact f.trans_eq (by unfold trialCost;ring)

theorem current_limit {R : ℝ} (q : Tendsto (fun y => Q y / y) atTop (𝓝 0)) (u : 0 < T) :
    ∀ η > (0:ℝ), ∀ᶠ y : ℝ in atTop,
      ∀ α, Band R Q y α → ∀ d : BalancedPulse b W S w Λ L F hi (clock α), Measurement d →
        ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) (T/y)),
          ‖y • (d.evolution.J t - current₀ d) -
            (y*t) • pulseSlope d₀.profile.data α t - slopeAt d₀ (y*t)‖ ≤ η := by
  intro η p
  obtain ⟨K,a,k⟩ := budget_exists b L hi
  let A := trialCost (chargeUnit ε) L T K
  let B := transferCost (chargeUnit ε) L T
  have l : 0 ≤ A := trialCost_nonneg _ _ a u.le
  have j : 0 ≤ B := transferCost_nonneg _ _ u.le
  let δ := η/(A+B+1)
  have v : 0 < δ := by unfold δ; positivity
  obtain ⟨X,h,f,m⟩ := trial_exists d₀ T v
  filter_upwards [current_scaled d₀ R k a v u,sublinear d₀ R q h m v,
    eventually_gt_atTop 0] with y c l₀ py α z d r
  filter_upwards [c z (l₀ z) d r,ae_restrict_mem measurableSet_Ioc] with t w b
  have i : y*t ∈ Icc (0:ℝ) T := ⟨mul_nonneg py.le b.1.le,
    (mul_comm ..).trans_le ((le_div_iff₀ py).mp b.2)⟩
  have g := approximation_gap d₀ m f v i
  rw [h.correct f (chargeUnit ε) L i.1,norm_sub_rev] at g
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add w g).trans ?_)
  change A*δ + B*δ ≤ η
  rw [← add_mul]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) v.le).trans_eq
    (mul_div_cancel₀ _ (by positivity : A+B+1 ≠ 0))

end Mixed


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
