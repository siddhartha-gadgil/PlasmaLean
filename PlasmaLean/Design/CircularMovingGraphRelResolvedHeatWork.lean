/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatChamber

/-! # Signed electrical work and actual measured reaction rates -/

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
theorem channel_int (t : ℝ)
    {B : ℝ} {f : Cell → ℝ} (m : Operation.Meter b.P (b.P.A+10*b.N) L B f) :
    IntegrableOn (fun z => f (phase r t z)) (vesselSI v Λ) := by
  have a := (Operation.cells_of_traces b.box r.traces).si
  have j : Measurable (Function.uncurry (fun t z => f (phase r t z))) := by
    simpa only [one_mul,phase] using (m.bounded a 1).meas
  have h : Measurable (fun z => f (phase r t z)) :=
    j.comp (show Measurable (fun z : Space => (t,z)) from measurable_const.prodMk measurable_id)
  apply IntegrableOn.of_bound (lt_top_iff_ne_top.mpr (vessel_finite v (mul_pos light_pos d.length)))
    h.aestronglyMeasurable B
  filter_upwards with z
  have w : f (phase r t z) ∈ Icc 0 B := m.bound _ (a.packed t z)
  rw [Real.norm_of_nonneg w.1]
  exact w.2


def reaction (t : ℝ) :=
  rateSum r.cells (Operation.deposit v.a.p) t - rateSum r.cells (Operation.radiation v.a.p) t -
    rateSum r.cells (Operation.extracted v.a.p b.P) t

def workRate (t : ℝ) := ∫ z in vesselSI v Λ, work r t z
def electricalWork (t : ℝ) := ∫ u in (0:ℝ)..t, workRate r u

theorem work_rate (h : Envelope v Λ D r.cells) (ht : t ∈ Retain.I) :
    workRate r t = supplied r t - Withdrawal.scale * reaction r t := by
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
  erw [workRate,supplied,reaction,← regional r h ht (Operation.deposit_meter (P:=b.P) (L:=L) v.a.p q).vacuum,
    ← regional r h ht (Operation.radiation_meter (P:=b.P) (L:=L) v.a.p q).vacuum,
    ← regional r h ht (Operation.extracted_meter (P:=b.P) (L:=L) v.a.p q).vacuum,
    ← integral_sub a c,← integral_sub (a.sub c) e,← integral_const_mul,
    ← integral_sub i (((a.sub c).sub e).const_mul _)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Pi.sub_apply,input_eq,add_sub_cancel_left]

end Pair

end Removal

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
