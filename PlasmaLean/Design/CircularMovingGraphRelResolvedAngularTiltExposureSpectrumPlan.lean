/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumJump

/-! # Approximate angular evolution on a shrinking interval -/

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
namespace Spectrum

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
variable (G : ℝ → PhaseHilbert)

open Discrepancy.Comparison

structure Plan (_d₀ : BalancedPulse b W S w Λ L F hi rate) (G : ℝ → PhaseHilbert)
    (T η y : ℝ) (α : Fin 6 → ℝ) (X : ℝ → Species.Phase → ℝ) : Prop where
  profile : Profile X
  start : Angular.Bound (X 0) η
  jump : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ r ∈ Icc (0:ℝ) T,
    Angular.Bound (⇑(G r) - forced X r +
      (y⁻¹ • Angular.jump (Mixed.clock α) δ (X r) - lap (X r))) (2*η)
  drift : ∀ d : BalancedPulse b W S w Λ L F hi (Mixed.clock α), ∀ᶠ n in atTop,
    ∀ s ∈ Icc (0:ℝ) (T/y), ∀ u ∈ Icc (0:ℝ) T,
      Angular.Bound (y⁻¹ • X u) η ∧ Angular.Bound (y⁻¹ • driftAt d n s (X u)) η

structure Prepared (X : ℝ → Species.Phase → ℝ) (T η γ t y : ℝ) {α : Fin 6 → ℝ}
    (d : BalancedPulse b W S w Λ L F hi (Mixed.clock α)) (n : ℕ) : Prop where
  trunc : ∀ u ∈ Icc (0:ℝ) 1, Truncated L ((d.evolution.run n).f u)
  phase : ∀ s ∈ Ioo (0:ℝ) t, ∀ u ∈ Icc (0:ℝ) T,
    Angular.Bound (y⁻¹ • X u) η ∧ Angular.Bound (y⁻¹ • driftAt d n s (X u)) η

  close : ∀ s ∈ Ioo (0:ℝ) t,
    Angular.Bound (Mixed.moving d₀ α (s+γ) - Exposure.moving d₀ (α 1) (s+γ)) η
  magnetic : ∀ s ∈ Ioo (0:ℝ) t,
    Angular.Bound (driftAt d n s (Mixed.moving d₀ α (s+γ)) -
      transport d₀ (Exposure.moving d₀ (α 1) (s+γ))) η
  orbit : ∀ s ∈ Ioo (0:ℝ) t, Angular.Bound
    (jump (Mixed.clock α) (d.evolution.ε n) (Mixed.moving d₀ α (s+γ)) - Mixed.speedAt d₀ α (s+γ)) η
  jump : ∀ r ∈ Icc (0:ℝ) T,
    Angular.Bound (⇑(G r) - forced X r +
      (y⁻¹ • Angular.jump (Mixed.clock α) (d.evolution.ε n) (X r) - lap (X r))) (2*η)

open Rates (scale_small)
variable {a : Spectrum} {X Y : ℝ → Species.Phase → ℝ} {T η γ R : ℝ}
    {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}


theorem Path.plan (h : a.Path R y α) (j : a.Pair X Y) (pt : 0 ≤ T)
    (b₁ : ∀ u ∈ Icc (0:ℝ) T, Angular.Bound (⇑(G u) - a.rhs X Y u) η)
    (p : 0 < η) :
    ∀ᶠ n in atTop, Plan d₀ G T η (y n) (α n) (a.shifted X Y (y n) (α n)) := by
  obtain ⟨A,_,l⟩ := Rates.bounded j.aux T
  obtain ⟨τ₀,v₀,f₀⟩ := Mixed.trial_near d₀ j.lead.toProfile T (half_pos p)
  obtain ⟨τ₁,v₁,f₁⟩ := Mixed.trial_near d₀ j.aux T (half_pos p)
  have m : Tendsto (fun n => T / y n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h.high
  filter_upwards [h.jump j b₁ p,scale_small l h.factor_small p,h.high.eventually f₀,
    h.high.eventually f₁,m.eventually (gt_mem_nhds (lt_min v₀.1 v₁.1)),
    h.factor_small.norm.eventually (gt_mem_nhds (by simp : ‖(0 : Fin 6 → ℝ)‖ < 1))]
    with n b e u v g z
  refine ⟨j.shift_profile _ _,?_,b,?_⟩
  · rw [shifted,show X 0 = 0 from funext j.lead.init,zero_add]
    exact e 0 ⟨le_rfl,pt⟩

  intro d
  filter_upwards [u (α n) d,v (α n) d] with k y x s b t r
  obtain ⟨w₀,w₁⟩ := le_min_iff.mp (b.2.trans g.le)
  obtain ⟨q₀,d₁⟩ := y s ⟨b.1,w₀⟩ t r
  obtain ⟨q₁,d₂⟩ := x s ⟨b.1,w₁⟩ t r
  refine ⟨Rates.join z.le q₀ q₁,?_⟩
  rw [driftAt,j.advect]
  exact Rates.join z.le d₁ d₂

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
