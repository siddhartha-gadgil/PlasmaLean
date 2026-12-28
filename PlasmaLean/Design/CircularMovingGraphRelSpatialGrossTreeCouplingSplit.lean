/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingForward

/-! # Splitting a coupled law into endpoint and occupation parts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Interval

namespace Gross.Transition

variable {X : Type} [MeasurableSpace X] {A B M : Measure X}
    {P Q : Measure (X × X)} {π : Measure (X × Bool × X)} {T : Tests X} {a : X → ℝ}

def strip (z : X × Bool × X) := (z.1,z.2.2)

theorem strip_meas : Measurable (strip : X × Bool × X → X × X) :=
  measurable_fst.prodMk (measurable_snd.comp measurable_snd)

def sectionOf (X : Type) (b : Bool) : Set (X × Bool × X) := {z | z.2.1 = b}

theorem section_meas (b : Bool) : MeasurableSet (sectionOf X b) :=
  measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const

def side (π : Measure (X × Bool × X)) (b : Bool) : Measure (X × X) :=
  (π.restrict (sectionOf X b)).map strip

instance [IsFiniteMeasure π] (b : Bool) : IsFiniteMeasure (side π b) := by
  unfold side
  infer_instance

theorem side_map (p : π.map Prod.snd = tags B M) (b : Bool) :
    (side π b).map Prod.snd = if b then B else M := by
  ext U h
  let S := {b} ×ˢ U
  have m : MeasurableSet S := (measurableSet_singleton _).prod h
  have e : strip ⁻¹' (Prod.snd ⁻¹' U) ∩ sectionOf X b =
      (Prod.snd : X × Bool × X → Bool × X) ⁻¹' S := by
    ext z
    simp [strip,sectionOf,S,and_comm]
  rw [side,Measure.map_apply measurable_snd h,
    Measure.map_apply strip_meas (measurable_snd h),
    Measure.restrict_apply (strip_meas (measurable_snd h)),e,
    ← Measure.map_apply measurable_snd m,p,tags,add_apply,
    Measure.map_apply (f:=Prod.mk true) (measurable_const.prodMk measurable_id) m,
    Measure.map_apply (f:=Prod.mk false) (measurable_const.prodMk measurable_id) m]
  cases b <;> simp [S,Set.preimage]

theorem split_integral {f g : X → ℝ} {w : X → ℝ}
    (u : Measurable f) (v : Measurable g) (j : Measurable w)
    (k : Integrable (fun z => w z.1 * marked f g z.2) π) :
    (∫ z, w z.1 * marked f g z.2 ∂π) =
      (∫ z, w z.1 * f z.2 ∂side π true) + ∫ z, w z.1 * g z.2 ∂side π false := by
  have e : (sectionOf X true)ᶜ = sectionOf X false := by
    ext z
    simp [sectionOf]
  have b := Measure.restrict_add_restrict_compl (μ:=π) (section_meas true)
  rw [e] at b
  conv_lhs => rw [← b]
  rw [integral_add_measure k.restrict k.restrict,side,side,
    integral_map (f:=fun z : X × X => w z.1 * f z.2) strip_meas.aemeasurable
      ((j.comp measurable_fst).mul (u.comp measurable_snd)).aestronglyMeasurable,
    integral_map (f:=fun z : X × X => w z.1 * g z.2) strip_meas.aemeasurable
      ((j.comp measurable_fst).mul (v.comp measurable_snd)).aestronglyMeasurable]
  congr 1
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (section_meas true)] with z l
    change z.2.1 = true at l
    simp [marked,strip,l]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (section_meas false)] with z l
  change z.2.1 = false at l
  simp [marked,strip,l]

end Gross.Transition

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
