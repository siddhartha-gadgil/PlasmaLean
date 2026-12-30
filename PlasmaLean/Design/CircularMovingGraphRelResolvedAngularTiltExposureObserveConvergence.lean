/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveStability
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveCurrent
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObservePrepared
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesReading

/-! # Strong current convergence on a clock faster than tritium -/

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
theorem Path.current_limit (h : Path a R y α)
    (u : 0 < T) :
    ∀ η > (0:ℝ), ∀ᶠ n in atTop,
      ∀ d : BalancedPulse b W S w Λ L F hi (Mixed.clock (α n)), Measurement d →
        ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) (T/y n)),
          ‖y n • (d.evolution.J t - current₀ d) -
            (y n*t) • pulseSlope d₀.profile.data (α n) t - slope a (chargeUnit ε) L (source d₀ 0) (y n*t)‖ ≤ η := by
  intro η p
  obtain ⟨K,j,k⟩ := budget_exists b L hi
  let A := Mixed.trialCost (chargeUnit ε) L T K
  let B := cost a (chargeUnit ε) L T
  have l : 0 ≤ A := Mixed.trialCost_nonneg _ _ j u.le
  have m : 0 ≤ B := cost_nonneg a _ _ u.le
  let δ := η/(A+B+1)
  have v : 0 < δ := by unfold δ; positivity
  obtain ⟨X,Y,G,w,f,i,o,m₀⟩ := approx a (source d₀ 0) v
  have w₀ := replace_pair w f
  filter_upwards [h.plan d₀ w₀ (by positivity : 0 ≤ T+1) (replace_eq w i) o v,
    h.current_scaled d₀ k j v u,h.ratios.near w₀ (chargeUnit ε) L T v]
    with n c g j₀ d r
  filter_upwards [g c d r,ae_restrict_mem measurableSet_Ioc] with t q b
  have e := h.py n
  have i₀ : y n*t ∈ Icc (0:ℝ) T := ⟨mul_nonneg e.le b.1.le,
    (mul_comm ..).trans_le ((le_div_iff₀ e).mp b.2)⟩
  have z := stability a (chargeUnit ε) L m₀ v i₀
  rw [correct w f i (chargeUnit ε) L i₀.1,norm_sub_rev] at z
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add q
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (j₀ _ i₀) z))).trans ?_)
  change A*δ + (δ + B*δ) ≤ η
  exact le_of_eq ((show A*δ + (δ + B*δ) = (A+B+1)*δ by ring).trans
    (mul_div_cancel₀ _ (by positivity : A+B+1 ≠ 0)))

end Observe


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
