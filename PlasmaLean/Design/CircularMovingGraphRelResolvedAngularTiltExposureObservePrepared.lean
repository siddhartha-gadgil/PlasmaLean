/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveJump
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObservePlan
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesAdvection

/-! # Comparison trials with a fixed initial forcing -/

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

variable {G : Species.Phase → ℝ}
theorem Path.plan (h : Path a R y α) (j : a.Pair X Y) (pt : 0 ≤ T)
    (v₀₀ : ∀ s, a.rhs X Y s = G - generator (primary 1) (X s))
    (b₁ : Angular.Bound (⇑(source d₀ 0) - G) η) (p : 0 < η) :
    ∀ᶠ n in atTop, Plan d₀ T η (y n) (α n) (a.shifted X Y (lift y α n)) := by
  obtain ⟨A,_,l⟩ := Rates.bounded j.aux T
  obtain ⟨τ₀,v₀,f₀⟩ := Mixed.trial_near d₀ j.lead.toProfile T (half_pos p)
  obtain ⟨τ₁,v₁,f₁⟩ := Mixed.trial_near d₀ j.aux T (half_pos p)
  have m : Tendsto (fun n => T / y n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h.high
  filter_upwards [h.jump j v₀₀ b₁ T p,Rates.scale_small l h.ratios.factor_small p,h.high.eventually f₀,
    h.high.eventually f₁,m.eventually (gt_mem_nhds (lt_min v₀.1 v₁.1)),
    h.ratios.factor_small.norm.eventually (gt_mem_nhds (by simp : ‖(0 : Fin 6 → ℝ)‖ < 1))]
    with n b e u v g z
  refine ⟨j.shift_profile (lift y α n),?_,b,?_⟩
  · rw [Rates.shifted,show X 0 = 0 from funext j.lead.init,zero_add]
    exact e 0 ⟨le_rfl,pt⟩

  intro d
  filter_upwards [u (α n) d,v (α n) d] with k y x s b t r
  obtain ⟨w₀,w₁⟩ := le_min_iff.mp (b.2.trans g.le)
  obtain ⟨q₀,d₁⟩ := y s ⟨b.1,w₀⟩ t r
  obtain ⟨q₁,d₂⟩ := x s ⟨b.1,w₁⟩ t r
  refine ⟨Rates.join z.le q₀ q₁,?_⟩
  rw [driftAt,j.advect]
  exact Rates.join z.le d₁ d₂

end Observe


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
