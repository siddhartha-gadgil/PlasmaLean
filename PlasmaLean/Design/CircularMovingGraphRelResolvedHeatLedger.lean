/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatSmall

/-! # Measured thermal stock decrease for every positive prefix -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Mild Rel.Transfer Mollifier Column
open Mild.Pulse Flight Rel.Kernel.Local.Reaction PhaseData
open scoped Classical
open Spatial Cuts PhotonCost Withdrawal
namespace Removal
open Distributed MeteredRun
open scoped Interval
open Conduction Planar.Kinetic MaxwellGroup Bath.Burn.Retain
namespace Pair

variable {τ β c e M w Λ L F t A B C : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S₀ : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b₀ : Family J x e M 10} {U : ℝ → Space → Cell}

variable {ρ ε K Δ : ℝ} {α : Fin 6 → ℝ} {D : Set Space}
    {b : Family J x (chargeUnit ε) M 10}
    {d : BalancedPulse b W S₀ w Λ L F hi rate} (r : Measurement d)

theorem workRate_integrable (h : Envelope v Λ D r.cells) : IntegrableOn (workRate r) Retain.I := by
  have q := (Operation.cells_of_traces b.box r.traces).nonneg
  have a := rateSum_int d r.traces (Operation.deposit_meter v.a.p q)
  have y := rateSum_int d r.traces (Operation.radiation_meter v.a.p q)
  have c := rateSum_int d r.traces (Operation.extracted_meter v.a.p q)
  exact ((supply_int r).sub (((a.sub y).sub c).const_mul Withdrawal.scale)).congr
    ((ae_restrict_mem measurableSet_Icc).mono fun _ ht => (work_rate r h ht).symm)

variable {δ : ℝ}

/-- Here δ is a permitted work rate in keV per initial electron per
second. The spatial integral of the absolute paired rate is bounded
at every time, even when individual crossings are large. -/
structure Ledger (δ : ℝ) : Prop where
  lower : Result v b.P r.cells
  small : Small r δ
  integrable : IntegrableOn (workRate r) Retain.I
  exact_work : ∀ t ∈ Retain.I, Withdrawal.scale * decrease r t =
    Withdrawal.scale * (cumulative r.cells (Operation.extracted v.a.p b.P) univ t +
      cumulative r.cells (Operation.radiation v.a.p) univ t -
      cumulative r.cells (Operation.deposit v.a.p) univ t) - electricalWork r t
  drop : ∀ t ∈ Ioc (0:ℝ) 10, 0.033999*electrons r.cells*t < decrease r t

theorem ledger (h : Envelope v Λ D r.cells) (p : Result v b.P r.cells)
    (s : Small r (min δ 0.000001)) : Ledger r δ := by
  have m := min_le_right δ (0.000001:ℝ)
  refine ⟨p,fun t ht => (s t ht).enlarge ?_,workRate_integrable r h,fun _ => work_balance r h,?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_left _ _) scale_pos.le) p.positive.le
  intro t ht
  have i := Ioc_subset_Icc_self ht
  have w := (abs_le.mp (s.prefix i)).2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left m scale_pos.le) p.positive.le) ht.1.le)
  apply lt_of_mul_lt_mul_left _ scale_pos.le
  linarith only [work_balance r h i,w,mul_lt_mul_of_pos_left (p.margin t ht) scale_pos]

/-- An arbitrary prescribed tolerance is uniform over all realizations
carrying the same comparison and wall envelopes. -/
theorem measured_ledger (g : Radials b y L hi) (C Z : ℝ) (p : 0 < δ) :
    ∀ᶠ Λ in atTop, ∀ {w W S₀ rate K D}
      {d : BalancedPulse b W S₀ w Λ L F hi rate} {r : Measurement d},
      Envelope v Λ D r.cells → Compared r.cells x y Λ (C*Λ^2) →
      ExactFields r K → FieldsCompared d (Z*Λ^2) → Ledger r δ := by
  filter_upwards [report g C,small b L Z (lt_min p (by norm_num : (0:ℝ) < 0.000001))]
    with Λ h j w W S₀ rate K D d r e i k f
  have a := h d r.traces i
  exact ledger r e (a.result (Setup.paid r.traces)) (j a k f)

end Pair

end Removal

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
