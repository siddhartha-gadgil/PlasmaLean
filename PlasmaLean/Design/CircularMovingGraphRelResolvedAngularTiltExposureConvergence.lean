/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureError
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialDenseTotal
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTrialCorrect

/-! # Uniform current convergence on one finite tritium exposure -/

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


variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
  {X : ℝ → Species.Phase → ℝ} {y T η γ : ℝ}

open Discrepancy.Comparison

theorem trial_exists (T : ℝ) (p : 0 < η) :
    ∃ X, Trial X ∧ Profile (forced X) ∧ Consistent d₀ X (T+1) η :=
  SpatialDensity.uniform (fun h _ p => dense h p) isCompact_Icc
    ((source_cont d₀).mono (fun _ k => k.1)) p

theorem current_limit (u : 0 < T) :
    ∀ η > (0:ℝ), ∀ᶠ y : ℝ in atTop,
      ∀ d : BalancedPulse b W S w Λ L F hi (clock y), Measurement d →
        ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) (T/y)),
          ‖y • (d.evolution.J t - current₀ d) - slopeAt d₀ (y*t)‖ ≤ η := by
  intro η p
  obtain ⟨K,a,k⟩ := budget_exists b L hi
  let A := trialCost (chargeUnit ε) L T K
  let B := transferCost (chargeUnit ε) L T
  have l : 0 ≤ A := trialCost_nonneg _ _ a u.le
  have j : 0 ≤ B := transferCost_nonneg _ _ u.le
  let δ := η/(A+B+1)
  have v : 0 < δ := by unfold δ; positivity
  obtain ⟨X,h,f,m⟩ := trial_exists d₀ T v
  filter_upwards [current_scaled d₀ h k a v m u,eventually_gt_atTop 0] with y c py d r
  filter_upwards [c d r,ae_restrict_mem measurableSet_Ioc] with t w b
  have i : y*t ∈ Icc (0:ℝ) T := ⟨mul_nonneg py.le b.1.le,
    (mul_comm ..).trans_le ((le_div_iff₀ py).mp b.2)⟩
  have g := approximation_gap d₀ m f v i
  rw [h.correct f (chargeUnit ε) L i.1,norm_sub_rev] at g
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add w g).trans ?_)
  change A*δ + B*δ ≤ η
  rw [← add_mul]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) v.le).trans_eq
    (mul_div_cancel₀ _ (by positivity : A+B+1 ≠ 0))


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
