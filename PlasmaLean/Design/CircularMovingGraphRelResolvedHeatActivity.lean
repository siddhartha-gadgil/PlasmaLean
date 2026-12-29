/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatSpeed

/-! # Activity bound for the actual electric work in each time slice -/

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

theorem work_integrable (ht : t ∈ Retain.I) :
    IntegrableOn (work r t) (vesselSI v Λ) := by
  have q := (Operation.cells_of_traces b.box r.traces).nonneg
  obtain ⟨M,j⟩ := balance r
  have a := channel_int r t (Operation.deposit_meter v.a.p q)
  have c := channel_int r t (Operation.radiation_meter v.a.p q)
  have e := channel_int r t (Operation.extracted_meter v.a.p q)
  have f : Measurable (input r t) := j.measurable.comp
    (show Measurable (fun z : Space => (t,z)) from measurable_const.prodMk measurable_id)
  have i : IntegrableOn (input r t) (vesselSI v Λ) :=
    IntegrableOn.of_bound (lt_top_iff_ne_top.mpr (vessel_finite v (mul_pos light_pos d.length)))
      f.aestronglyMeasurable M (j.source t ht)
  apply (i.sub (((a.sub c).sub e).const_mul Withdrawal.scale)).congr
  filter_upwards with z
  simp only [Pi.sub_apply,input_eq,add_sub_cancel_left]

def multiplier (P : Parameters) (N L ε : ℝ) := workCeiling P N L 1 * eScale ε

/-- Control the norm before spatial integration. In particular one may
restrict to any part of the vessel, without a surface cost. -/
theorem work_majorant (h : ExactFields r K) (f : FieldsCompared d C)
    (ht : t ∈ Retain.I) :
    Majorant (vesselSI v Λ) (fun z => ‖work r t z‖)
      (multiplier b.P b.N L ε * (SI.light^3*C)) := by
  have q : 0 ≤ workCeiling b.P b.N L 1 := by
    have i := (norm_nonneg _).trans (flux_bound r 2 t 0)
    unfold workCeiling
    positivity
  have a := (BalancedPulse.field_cost (D:=vesselSI v Λ) f ht).1
  apply (a.times (show 0 ≤ multiplier b.P b.N L ε by unfold multiplier eScale; positivity)).covers
    (fun _ => norm_nonneg _) (work_integrable r ht).norm.aestronglyMeasurable
  filter_upwards [r.field_change ht] with z i
  have j := i.1
  rw [(h.fixed 0 z (Or.inl rfl)).1,sub_zero] at j
  apply (work_bound r j).trans
  rw [multiplier,workCeiling,workCeiling,abs_one,abs_of_nonneg ((norm_nonneg _).trans j)]
  exact le_of_eq (by ring)

theorem rate_bound (h : ExactFields r K) (f : FieldsCompared d C)
    (ht : t ∈ Retain.I) :
    ‖workRate r t‖ ≤ multiplier b.P b.N L ε * (SI.light^3*C) :=
  (norm_integral_le_integral_norm _).trans (work_majorant r h f ht).cost

end Pair

end Removal

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
