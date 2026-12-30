/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesReading
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesCover
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesTransfer
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesTrialCorrect

/-! # Uniform strong current convergence along arbitrary angular paths -/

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


namespace Rates
variable (a : Rates)
  {X Y : ℝ → Species.Phase → ℝ} {y T η γ R : ℝ} {Q : ℝ → ℝ}

variable {a} {α : ℕ → Fin 6 → ℝ}

theorem Path.current_limit (h : a.Path R α) (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (u : 0 < T) :
    ∀ η > (0:ℝ), ∀ᶠ n in atTop,
      ∀ d : BalancedPulse b W S w Λ L F hi (Mixed.clock (α n)), Measurement d →
        ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) (T/α n 1)),
          ‖α n 1 • (d.evolution.J t - current₀ d) -
            (α n 1*t) • pulseSlope d₀.profile.data (α n) t - a.slopeAt d₀ (α n 1*t)‖ ≤ η := by
  intro η p
  obtain ⟨K,j,k⟩ := budget_exists b L hi
  let A := Mixed.trialCost (chargeUnit ε) L T K
  let B := a.transferCost (chargeUnit ε) L T
  have l : 0 ≤ A := Mixed.trialCost_nonneg _ _ j u.le
  have m : 0 ≤ B := a.transferCost_nonneg _ _ u.le
  let δ := η/(A+B+1)
  have v : 0 < δ := by unfold δ; positivity
  obtain ⟨X,Y,w,f,o⟩ := a.uniform (isCompact_Icc (a:=(0:ℝ)) (b:=T+1))
    ((source_cont d₀).mono (fun _ s => s.1)) v
  filter_upwards [h.plan d₀ w (by positivity : 0 ≤ T+1) o v,
    h.high.eventually (Mixed.current_scaled d₀ R k j v u),
    h.near w (chargeUnit ε) L T v,h.high.eventually (eventually_gt_atTop 0)]
    with n c g j₀ e d r

  filter_upwards [g (h.band n) c d r,ae_restrict_mem measurableSet_Ioc] with t q b
  have i : α n 1*t ∈ Icc (0:ℝ) T := ⟨mul_nonneg e.le b.1.le,
    (mul_comm ..).trans_le ((le_div_iff₀ e).mp b.2)⟩
  have z := a.approximation_gap d₀ o f v i
  rw [w.correct f (chargeUnit ε) L i.1,norm_sub_rev] at z
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add q
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (j₀ _ i) z))).trans ?_)
  change A*δ + (δ + B*δ) ≤ η
  exact le_of_eq ((show A*δ + (δ + B*δ) = (A+B+1)*δ by ring).trans
    (mul_div_cancel₀ _ (by positivity : A+B+1 ≠ 0)))

end Rates


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
