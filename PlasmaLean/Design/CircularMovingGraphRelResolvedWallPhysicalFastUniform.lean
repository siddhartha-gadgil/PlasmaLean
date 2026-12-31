/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWindow
public import PlasmaLean.Design.CircularMovingGraphRelResolvedUniformBudget
public import PlasmaLean.Design.CircularMovingGraphRelResolvedUniformPrefix

/-! # Suppression of the high tail for any rapid sequence of stopped pulses -/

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
open LaunchCap Pulse RelJump
open Rel.Kernel.Local.Reaction
open SheetRun
open Pulse.Discrepancy.Exterior Pulse.Exterior Column
open Pulse.Discrepancy Pulse.Transport Pulse.Discrepancy.Comparison
open Average (Spacetime)

variable {τ β e T P₀ R N Q L S A : ℝ} {P : Parameters}
    {v : Device τ β} {p : 0 ≤ T} {s : Sensors}
    {δ ε : ℕ → ℝ} {k : ℕ → MaxwellGroup.Kernel}
    {w Λ : ℝ} {pw : 0 < w} {pl : 0 < Λ} {f₀ : Total}
    {α : ℕ → Fin 6 → ℝ}

open WallPhysical.Fast

theorem rapid_cube (q : Fin 6 → ℝ) (_pq : 1 ≤ Q)
    (rapid : ∀ i, q i ≠ 0 → Tendsto (fun n => α n i) atTop atTop)
    {κ : ℝ} (_j : 0 < κ) :
    ∀ᶠ n in atTop, WallPhysical.Fast.Rapid q Q κ (fun i t => α n i / t^3) := by
  have l : ∀ i, ∀ᶠ n in atTop, q i ≠ 0 → (κ^2)⁻¹*(Q+1)^3 ≤ α n i := by
    intro i
    by_cases e : q i = 0
    · exact Eventually.of_forall fun _ h => (h e).elim
    filter_upwards [(rapid i e).eventually (eventually_ge_atTop _)] with n r
    exact fun _ => r
  filter_upwards [eventually_all.mpr l] with n a
  intro i s t ht
  rw [le_div_iff₀ (pow_pos ht.1 3)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 3)
    (by positivity)).trans (a i s)

variable (r : ∀ n, Run v pw pl e T p P P₀ R N Q L s f₀ (k n)
    (cube_meas (α n)) (δ n))

/-- Small global L¹ tail on every stopped prefix, with no convergence
requirement on the spatial geometry or even on the stopping times. -/
theorem Run.rapid_tail {W : ℝ} (bound : Run.Bounded r W) (pq : 1 ≤ Q) (hq : P₀ ≤ Q)
    (rapid : ∀ i, charges e i ≠ 0 → Tendsto (fun n => α n i) atTop atTop)
    (small : ∀ n, 0 < δ n) (thin : Tendsto δ atTop (𝓝 0))
    (η : ℝ) (a : 0 < η) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 (r n).time,
      ‖MomentumCut.tail 0 (Q+1) ((r n).f t)‖ ≤ η := by
  obtain ⟨C,c,u⟩ := exterior (r 0).source (zero_le_one.trans pq) p f₀
    (enlarge_start (r 0).prepared.1 hq).momentum (Λ*R) (‖Transport.electric‖ * W)
  let κ := η / (C+1)
  have j : 0 < κ := by unfold κ; positivity
  have m : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨thin,Eventually.of_forall small⟩
  filter_upwards [bound,rapid_cube _ pq rapid j,m.eventually (u κ j)] with n h b d
  intro t ht
  have v (t : ℝ) (g : t ∈ Icc 0 (r n).time) (x : Space) :
      ‖(E (k n) (r n).pos.le (prefixHistory (r n).le (r n).u)).val t x‖ ≤
        ‖Transport.electric‖ * W := by
    let U : Transport.Values :=
      ((k n).observe (extend (r n).pos.le (prefixHistory (r n).le (r n).u) t) x,
        (r n).D.val t x)
    exact (Transport.electric.le_opNorm U).trans (mul_le_mul_of_nonneg_left (h t g x)
      (norm_nonneg _))
  refine (d (r n).pulse (r n).le b v t ht).trans ?_
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) j.le).trans_eq
    (div_mul_cancel₀ η (by positivity))

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
