/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureForces

/-! # Simultaneous consistency controls up to a fixed exposure -/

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

structure Prepared (X : ℝ → Species.Phase → ℝ) (T η γ t : ℝ) {y : ℝ}
    (d : BalancedPulse b W S w Λ L F hi (clock y)) (n : ℕ) : Prop where
  trunc : ∀ u ∈ Icc (0:ℝ) 1, Truncated L ((d.evolution.run n).f u)
  phase : ∀ s ∈ Ioo (0:ℝ) t, ∀ u ∈ Icc (0:ℝ) T,
    Angular.Bound (y⁻¹ • X u) η ∧ Angular.Bound (y⁻¹ • driftAt d n s (X u)) η
  magnetic : ∀ s ∈ Ioo (0:ℝ) t, Angular.Bound
    (driftAt d n s (moving d₀ y (s+γ)) - transport d₀ (moving d₀ y (s+γ))) η
  orbit : ∀ s ∈ Ioo (0:ℝ) t, Angular.Bound
    (jump (clock y) (d.evolution.ε n) (moving d₀ y (s+γ)) - speedAt d₀ y (s+γ)) η
  jump : ∀ u ∈ Icc (0:ℝ) T, Angular.Bound
    (y⁻¹ • Angular.jump (clock y) (d.evolution.ε n) (X u) - lap (X u)) η

theorem prepare (h : Profile X) (T : ℝ) (p : 0 < η) :
    ∃ τ ∈ Ioc (0:ℝ) 1, ∀ᶠ y : ℝ in atTop,
      ∀ d : BalancedPulse b W S w Λ L F hi (clock y), ∀ t ∈ Ioc (0:ℝ) τ,
      ∀ γ > (0:ℝ), ∀ᶠ n in atTop, Prepared d₀ X T η γ t d n := by
  obtain ⟨τ,q,g⟩ := trial_near d₀ h T p
  obtain ⟨σ,i,f⟩ := moving_near d₀ p
  refine ⟨min τ σ,⟨lt_min q.1 i.1,(min_le_left ..).trans q.2⟩,?_⟩
  filter_upwards [g,eventually_gt_atTop 0] with y a py
  intro d t ht γ b
  have tend : Tendsto d.evolution.ε atTop (𝓝[>] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨d.evolution.thin,Eventually.of_forall d.evolution.pos⟩
  filter_upwards [a d,f y py.le d,initial_truncated d,tend.eventually
    (mismatch_near d₀.profile.data (primary_pos py.le) b p),
    tend.eventually (h.jump_scaled T py p)] with n w m k l z
  refine ⟨k,fun s e => w s ⟨e.1.le,e.2.le.trans (ht.2.trans (min_le_left ..))⟩,?_,
    fun s e => l s e.1.le,z⟩
  intro s e
  exact m s ⟨e.1.le,e.2.le.trans (ht.2.trans (min_le_right ..))⟩ _ (add_pos e.1 b)


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
