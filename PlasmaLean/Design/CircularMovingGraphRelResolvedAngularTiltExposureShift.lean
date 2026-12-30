/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureResidual

/-! # Removing endpoint shifts for the corrected orbit -/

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

theorem Profile.right (h : Profile X) (y t : ℝ) (p : 0 < η) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ),
      Angular.Bound (y⁻¹ • X (y*(t+γ)) - y⁻¹ • X (y*t)) η := by
  have c : Continuous (fun γ => y⁻¹ • pack (X (y*(t+γ)))) :=
    (continuous_const (y:=y⁻¹)).smul (h.strong.comp
      (show Continuous (fun γ => y*(t+γ)) by fun_prop))
  have a := ((Metric.tendsto_nhds.mp (c.tendsto 0)) _ p).filter_mono
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  filter_upwards [a] with γ e
  rw [add_zero] at e
  refine (difference_bound e.le).congr ?_
  exact ((Lp.coeFn_smul ..).trans ((pack_ae (h.test _).mem).const_smul _)).sub
    ((Lp.coeFn_smul ..).trans ((pack_ae (h.test _).mem).const_smul _))

theorem corrected_right (h : Profile X) (q : 0 ≤ y) (u : 0 ≤ t) (p : 0 < η) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), Angular.Bound
      (corrected d₀ y X (t+γ) - corrected d₀ y X t) η := by
  filter_upwards [angular_right d₀.profile.data (primary_pos q) (half_pos p) t u,
    h.right y t (half_pos p)] with γ a j
  rw [corrected,corrected,add_sub_add_comm]
  exact (a.add j).mono (add_halves _).le

theorem Trial.start (h : Trial X) (y : ℝ) :
    corrected d₀ y X 0 = launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) := by
  have w : X 0 = 0 := funext h.init
  rw [corrected,moving,Angular.angular_zero,mul_zero,w,smul_zero,add_zero]

theorem Trial.initial (h : Trial X) (q : 0 ≤ y) (p : 0 < η) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), ∀ f : ℝ → Species.Total,
      ⇑(f 0) =ᵐ[Species.ν] launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) →
      Angular.size (Angular.discrepancy f (witness d₀ y X γ) 0) ≤ η := by
  filter_upwards [corrected_right d₀ h.toProfile q le_rfl p,self_mem_nhdsWithin] with γ c z
  intro f e
  rw [Angular.discrepancy,witness_eval _ z (by norm_num)]
  rw [h.start d₀] at c
  exact (c.swap.congr (e.symm.sub EventuallyEq.rfl)).le


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
