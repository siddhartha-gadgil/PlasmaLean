/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesOperators
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTailSignal

/-! # A positive common decay rate on the finite set of damped dipoles -/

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

def Lower (L c : ℝ) : Prop :=
  0 < c ∧ c ≤ gap L ∧ ∀ i : Fin 6, 0 < a.k i → c ≤ a.k i * gap L

theorem lower (L : ℝ) : ∃ c, a.Lower L c := by
  have z : ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ i, 0 < a.k i → c ≤ a.k i * gap L := by
    apply eventually_all.mpr
    intro i
    by_cases k : 0 < a.k i
    · filter_upwards [Ioo_mem_nhdsGT (mul_pos k (gap_pos L))] with _ h _
      exact h.2.le
    exact Eventually.of_forall fun _ p => (k p).elim
  obtain ⟨c,h,w⟩ := (z.and (Ioo_mem_nhdsGT (gap_pos L))).exists
  exact ⟨c,w.1,w.2.le,h⟩

theorem decay {c : ℝ} (l : a.Lower L c) (p : 0 ≤ s) :
    Mask (a.rateMask L s) (Real.exp (-c*s)) := by
  refine ⟨(a.rate_mask L p).meas,?_⟩
  intro y
  unfold rateMask
  split
  next h =>
    rw [abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    have b := h.1
    have m := h.2.1
    apply mul_le_mul_of_nonneg_right _ p
    apply neg_le_neg
    apply le_trans (l.2.2 _ b)
    rw [gap,← mul_div_assoc,mul_comm (a.k y.1)]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact pow_le_pow_left₀ m.le
      (h.2.2.trans ((le_abs_self L).trans (le_add_of_nonneg_right zero_le_one))) _
  rw [abs_zero]
  exact (Real.exp_pos _).le

end Rates

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
