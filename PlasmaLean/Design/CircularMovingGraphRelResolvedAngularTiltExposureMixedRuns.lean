/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedCompare
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedPrepare

/-! # Uniform comparison on every short pulse run -/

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

theorem compare_all (R T : ℝ) (k : Budget b L hi K) (p : 0 ≤ K) (e : 0 < η) :
    ∀ᶠ y : ℝ in atTop, ∀ {Q : ℝ → ℝ} {α}, Band R Q y α →
      ∀ {X}, Plan d₀ (T+1) η y α X → ∀ d : BalancedPulse b W S w Λ L F hi (clock α),
      ∀ t ∈ Ioc (0:ℝ) (T/y), ∀ᶠ n in atTop,
      Angular.Bound (y • (⇑((d.evolution.run n).f t) - moving d₀ α t) - X (y*t))
        (((T+1) * charge K + 2) * η) := by
  obtain ⟨σ,u,f⟩ := small_time (4*K) zero_lt_one
  have l : Tendsto (fun y : ℝ => T/y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    tendsto_id
  filter_upwards [prepare d₀ R (T+1) e,eventually_gt_atTop 0,l.eventually (gt_mem_nhds u.1)]
    with y c q v Q α z X h d t b
  have r := b.2.trans v.le
  have x := mul_pos b.1 e
  obtain ⟨γ,⟨i,g⟩,init,a'⟩ :=
    ((eventually_mem_set.mpr (Ioc_mem_nhdsGT (inv_pos.mpr q))).and
      ((initial d₀ h.profile z.pos y x h.start).and
        (corrected_right d₀ h.profile z.pos y b.1.le x))).exists
  have l' : y*(t+γ) ≤ T+1 := by
    rw [mul_add,mul_comm y t]
    exact add_le_add ((le_div_iff₀ q).mp b.2)
      ((mul_le_mul_of_nonneg_left g q.le).trans_eq (mul_inv_cancel₀ q.ne'))
  have j := b.2.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) q.le)
  filter_upwards [c z h d t ⟨b.1,j⟩ γ i l'] with n ready
  refine compare_scaled d₀ h.profile k p e z.pos q ⟨b.1,r.trans u.2⟩ i l' ready
    (init _ ?_) a' ((show 4*t*K = t*(4*K) by ring).trans_le (f _ ⟨b.1.le,r⟩))
  rw [phase_at_zero]
  exact d.profile.data.law

end Mixed


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
