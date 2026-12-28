/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentExtend

/-! # The vector current functional on a measured observation window -/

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

namespace Gross.Current
open scoped Interval
open Gross.Clock Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}


/-- Retain the prescribed current as well as the two scalar fields. -/
structure Evolution (D W A : Set Space) (M : ℝ)
    (ρ S : ℝ → Space → ℝ) (J : ℝ → Space → Space) : Prop where
  ne : D.Nonempty
  region : Clock.Window D W A J
  law : Channel W M ρ S J

def reading (D : Set Space) (J : ℝ → Space → Space) (F : C(Space,Space)) (t : ℝ) :=
  ∫ x in D, ⟪F x,J t x⟫

variable (e : Evolution D W A M ρ S J)
variable {f : ℝ × Space → ℝ} {F : C(Space,Space)}

theorem meas_inner {Y : Type*} [MeasurableSpace Y] {u v : Y → Space}
    (m : Measurable u) (n : Measurable v) : Measurable (fun y => ⟪u y,v y⟫) :=
  (show Continuous (fun q : Space × Space => ⟪q.1,q.2⟫) from
    continuous_fst.inner continuous_snd).measurable.comp (m.prodMk n)

theorem Evolution.accepted (e : Evolution D W A M ρ S J) : Admitted D ρ S :=
  ⟨e.ne,_,_,_,_,e.region,e.law⟩

theorem Evolution.space (e : Evolution D W A M ρ S J) (F : C(Space,Space)) (hs : s ∈ I) :
    IntegrableOn (fun x => ⟪F x,J s x⟫) D := by
  have m : Measurable (J s) := e.law.current.comp (measurable_const.prodMk measurable_id)
  have k : IntegrableOn (fun x => ‖F x‖) D :=
    (F.continuous.norm.continuousOn.integrableOn_compact
      e.region.reg.bd.isCompact_closure).mono_set subset_closure
  apply (k.mul_const M).mono' (meas_inner F.continuous.measurable m).aestronglyMeasurable
  filter_upwards [ae_restrict_of_ae_restrict_of_subset e.region.sub (e.law.flux s hs)] with x h
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

theorem Evolution.time (e : Evolution D W A M ρ S J) (F : C(Space,Space))
    (ha : a ∈ I) (hb : b ∈ I) : IntervalIntegrable (reading D J F) volume a b := by
  have m : StronglyMeasurable (reading D J F) :=
    StronglyMeasurable.integral_prod_right
      ((meas_inner (F.continuous.measurable.comp measurable_snd) e.law.current).stronglyMeasurable)
  have d := e.region.reg
  obtain ⟨B,k⟩ := d.bd.isCompact_closure.exists_bound_of_continuousOn F.continuous.continuousOn
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound measure_Ioc_lt_top m.aestronglyMeasurable (volume.real D * (B*M)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have l := uIcc_subset_Icc ha hb (uIoc_subset_uIcc ht)
  rw [reading,← smul_eq_mul,← setIntegral_const]
  apply norm_integral_le_of_norm_le
    (integrableOn_const (C:=B*M) (d.bd.measure_lt_top (μ:=volume)).ne)
  filter_upwards [ae_restrict_mem d.op.measurableSet,
    ae_restrict_of_ae_restrict_of_subset e.region.sub (e.law.flux t l)] with x hx j
  have r := k x (subset_closure hx)
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul r j (norm_nonneg _) ((norm_nonneg _).trans r))

def Evolution.price (e : Evolution D W A M ρ S J) : Functional :=
  fun s t =>
  { toFun := fun F => ∫ u in s.val..t.val, reading D J F u
    map_add' := by
      intro F G
      rw [← intervalIntegral.integral_add (e.time F s.property t.property)
        (e.time G s.property t.property)]
      apply intervalIntegral.integral_congr
      intro u hu
      have v := uIcc_subset_Icc s.property t.property hu
      simpa only [reading,add_apply,inner_add_left] using
        integral_add (e.space F v) (e.space G v)
    map_smul' := by
      intro r F
      simp only [reading,smul_apply,real_inner_smul_left,integral_const_mul,
        intervalIntegral.integral_const_mul,smul_eq_mul,RingHom.id_apply] }

end Gross.Current

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
