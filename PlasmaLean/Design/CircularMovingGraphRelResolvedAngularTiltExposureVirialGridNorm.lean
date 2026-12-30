/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialGrid

/-! # The quadratic coefficient of the squared response cannot vanish on the rim -/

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

namespace Quartic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem squared (Z V W : H) (r s : ℝ) :
    ‖(s^2/2) • Z + s • V + W‖^2 - (s^4/4)*r =
      value (‖W‖^2) (2*⟪V,W⟫) (‖V‖^2+⟪Z,W⟫) ⟪Z,V⟫ ((‖Z‖^2-r)/4) s := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_right,inner_add_left,real_inner_smul_left,real_inner_smul_right]
  simp only [real_inner_self_eq_norm_sq,real_inner_comm V Z,real_inner_comm W V,real_inner_comm W Z,
    value]
  ring

theorem lower {Z V W : H} {R b : ℝ} (p : 0 < b) (q : 1 ≤ t)
    (z : ‖Z‖ ≤ R) (v : b ≤ ‖V‖) (w : ‖W‖^2 ≤ (b^2/(4*(|R|+1)))^2) :
    b^2/2 ≤ t^2 * (‖V‖^2+⟪Z,W⟫) := by
  have a : 0 < |R|+1 := by positivity
  have c : ‖W‖ ≤ b^2/(4*(|R|+1)) := le_of_sq_le_sq w (by positivity)
  have e := mul_le_mul (z.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
    c (norm_nonneg _) a.le
  have g : (|R|+1)*(b^2/(4*(|R|+1))) = b^2/4 := by field_simp
  have j := (abs_real_inner_le_norm Z W).trans (e.trans_eq g)
  have k : b^2/2 ≤ ‖V‖^2+⟪Z,W⟫ := by
    linarith only [(abs_le.mp j).1,pow_le_pow_left₀ p.le v 2,sq_nonneg b]
  exact k.trans (le_mul_of_one_le_left (le_trans (by positivity) k) (one_le_pow₀ q))

end Quartic

/-- One of five equally spaced exposures has a definite gap, uniformly
even in the unknown constant term and the proposed quartic coefficient. -/
theorem five_gap {R b : ℝ} (p : 0 < b) :
    ∃ η > (0:ℝ), ∀ t ≥ (1:ℝ),
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (Z V W : H) (r : ℝ),
    ‖Z‖ ≤ R → b ≤ ‖V‖ → ∃ s, Five t s ∧
      η ≤ |‖(s^2/2) • Z + s • V + W‖^2 - (s^4/4)*r| := by
  let η := min (b^2/2) ((b^2/(4*(|R|+1)))^2) / 40
  refine ⟨η,by unfold η; positivity,?_⟩
  intro t q H _ _ Z V W r z v
  by_contra! h
  simp_rw [Quartic.squared] at h
  obtain ⟨a,c⟩ := Quartic.small h
  have e : 40*η = min (b^2/2) ((b^2/(4*(|R|+1)))^2) := by unfold η; ring
  rw [e] at a c
  exact (c.trans_le (min_le_left ..)).not_ge
    (Quartic.lower p q z v (a.le.trans (min_le_right ..)))

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
