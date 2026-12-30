/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalChamber

/-! # Separate accounting of the field work on electrons and slow helium -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Withdrawal
open PhotonCost Conduction Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic Column MaxwellGroup

variable {τ b c ε Λ tol t : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)

theorem channel_int (pl : 0 < Λ) (t : ℝ)
    {B : ℝ} {f : Cell → ℝ} (m : Operation.Meter P (P.A+10*N) L B f) :
    IntegrableOn (fun z => f (r.phase t z)) (vessel d (SI.light*Λ)) := by
  have a := (Distributed.cells r).si
  have j : Measurable (Function.uncurry (fun t z => f (r.phase t z))) := by
    simpa only [one_mul,MeteredRun.phase] using (m.bounded a 1).meas
  have h : Measurable (fun z => f (r.phase t z)) :=
    j.comp (show Measurable (fun z : Space => (t,z)) from measurable_const.prodMk measurable_id)
  apply IntegrableOn.of_bound (lt_top_iff_ne_top.mpr (vessel_finite d (mul_pos light_pos pl)))
    h.aestronglyMeasurable B
  filter_upwards with z
  have w : f (r.phase t z) ∈ Icc 0 B := m.bound _ (a.packed t z)
  rw [Real.norm_of_nonneg w.1]
  exact w.2

def reaction (t : ℝ) :=
  reading r (Operation.deposit d.a.p) t - reading r (Operation.radiation d.a.p) t -
    reading r (Operation.extracted d.a.p P) t

def workRate (t : ℝ) := ∫ z in vessel d (SI.light*Λ), work r t z

def inputRate (t : ℝ) := ∫ z in vessel d (SI.light*Λ), input r t z

theorem work_rate (pl : 0 < Λ) (ht : t ∈ Retain.I) :
    workRate r t = inputRate r t - scale * reaction r t := by
  let V := vessel d (SI.light*Λ)
  have q := (Distributed.cells r).nonneg
  obtain ⟨M,b⟩ := pair_balance r
  have a := channel_int r pl t (Operation.deposit_meter d.a.p q)
  have c := channel_int r pl t (Operation.radiation_meter d.a.p q)
  have e := channel_int r pl t (Operation.extracted_meter d.a.p q)
  have f : Measurable (input r t) := b.measurable.comp
    (show Measurable (fun z : Space => (t,z)) from measurable_const.prodMk measurable_id)
  have i : IntegrableOn (input r t) V :=
    IntegrableOn.of_bound (lt_top_iff_ne_top.mpr (vessel_finite d (mul_pos light_pos pl)))
      f.aestronglyMeasurable M (b.source t ht)
  erw [workRate,inputRate,reaction,reading,reading,reading,
    ← integral_sub a c,← integral_sub (a.sub c) e,← integral_const_mul,
    ← integral_sub i (((a.sub c).sub e).const_mul _)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Pi.sub_apply,input_eq,add_sub_cancel_left]

theorem input_int (pl : 0 < Λ) : IntegrableOn (inputRate r) Retain.I := by
  obtain ⟨M,b⟩ := pair_balance r
  have u : StronglyMeasurable (inputRate r) :=
    b.measurable.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (vessel d (SI.light*Λ)))
  apply IntegrableOn.of_bound measure_Icc_lt_top u.aestronglyMeasurable
    (M * volume.real (vessel d (SI.light*Λ)))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact norm_setIntegral_le_of_norm_le_const_ae
    (lt_top_iff_ne_top.mpr (vessel_finite d (mul_pos light_pos pl))) (b.source t ht)

end Withdrawal
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
