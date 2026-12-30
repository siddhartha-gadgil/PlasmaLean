/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedWitness

/-! # Shift estimates permitting a small initial corrector -/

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
theorem corrected_right (h : Profile X) (q : ∀ i, 0 ≤ α i) (y : ℝ) (u : 0 ≤ t) (p : 0 < η) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), Angular.Bound
      (corrected d₀ α y X (t+γ) - corrected d₀ α y X t) η := by
  filter_upwards [angular_right d₀.profile.data q (half_pos p) t u,
    h.right y t (half_pos p)] with γ a j
  rw [corrected,corrected,add_sub_add_comm]
  exact (a.add j).mono (add_halves _).le

theorem initial (h : Profile X) (q : ∀ i, 0 ≤ α i) (y : ℝ) (p : 0 < η)
    {a : ℝ} (start : Angular.Bound (X 0) a) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), ∀ f : ℝ → Species.Total,
      ⇑(f 0) =ᵐ[Species.ν] launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) →
      Angular.size (Angular.discrepancy f (witness d₀ α y X γ) 0) ≤ η + |y⁻¹| * a := by
  filter_upwards [corrected_right d₀ h q y le_rfl p,self_mem_nhdsWithin] with γ c z f e
  rw [Angular.discrepancy,witness_eval _ z (by norm_num)]
  have key := c.add (start.smul y⁻¹)
  rw [show corrected d₀ α y X 0 = launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) +
    y⁻¹ • X 0 by rw [corrected,moving,Angular.angular_zero,mul_zero],← sub_sub,
    sub_add_cancel] at key
  exact (key.swap.congr (e.symm.sub EventuallyEq.rfl)).le

end Mixed


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
