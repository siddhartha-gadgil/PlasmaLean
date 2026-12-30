/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetDelta

/-! # The regularized Lorentz fields converge to the smooth launch at short times -/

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

variable (d : BalancedPulse b W S w Λ L F hi rate)
open Average

theorem force_limit (R : ℝ) {η : ℝ} (p : 0 < η) :
    ∃ τ ∈ Ioc (0:ℝ) 1, ∀ᶠ n : ℕ in atTop,
      let m := d.evolution.run n
      ∀ t ∈ Icc (0:ℝ) τ,
        (∫ z in ball (0:Space) R,
          ‖(Species.E (d.evolution.k n) (by norm_num : (0:ℝ) ≤ 10) m.u).val t z‖^2) +
        (∫ z in ball (0:Space) R,
          ‖(Species.B (d.evolution.k n) (by norm_num : (0:ℝ) ≤ 10) m.D m.u).val t z -
            LaunchStress.magnetic v w Λ z‖^2) ≤ η := by
  let C := ‖readE‖^2 + ‖readB‖^2
  have c : Continuous (fun t : ℝ => C*t^2) := by fun_prop
  have l : ∀ᶠ t in 𝓝[>] (0:ℝ), C*t^2 < η :=
    (c.continuousAt.eventually (gt_mem_nhds (by simp [p]))).filter_mono nhdsWithin_le_nhds
  obtain ⟨a,j,i⟩ := (l.and (eventually_mem_nhdsWithin)).exists
  obtain ⟨δ,q,h⟩ := delta_limit d R (show 0 < a from i)
  refine ⟨δ,q,?_⟩
  filter_upwards [h] with n e
  intro m t ht
  have b := delta_ae d n t
  refine (add_le_add (field_square readE R (b.mono fun _ y => y.1))
    (field_square readB R (b.mono fun _ y => y.2))).trans ?_
  rw [← add_mul]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (e t ht) 2)
    (by positivity)).trans j.le

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
