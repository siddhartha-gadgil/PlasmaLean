/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBulkRate
public import PlasmaLean.Design.CircularMovingGraphWeakSpeed

/-! # Joint measurability across moving observation times -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation


namespace Persist
open Metric



namespace Flights
open scoped RealInnerProductSpace Classical





open Liouville


variable {G : Vec3 → Vec3} {k : ℝ} {φ : ℝ → Phase → Phase} {U : Set Space}


open scoped NNReal ENNReal






theorem clear_joint (f : ReversibleFlow k G φ) (op : IsOpen U) :
    IsOpen {p : ℝ × Phase | p.2 ∈ clearLeg φ U p.1} := by
  let Y := Icc (0:ℝ) 1
  let _ : CompactSpace Y := isCompact_iff_compactSpace.mp isCompact_Icc
  let F := fun y : (ℝ × Phase) × Y => loc (φ (-(y.2.val*y.1.1)) y.1.2)
  have c : Continuous F := loc_cont.comp (f.joint.comp (by fun_prop :
    Continuous (fun y : (ℝ × Phase) × Y => (-(y.2.val*y.1.1),y.1.2))))
  have o := (isClosedMap_fst_of_compactSpace _ (op.isClosed_compl.preimage c)).isOpen_compl
  convert (isOpen_lt (continuous_fst (Y := Phase)) (continuous_const (y := (0:ℝ)))).union o using 1
  ext p
  simp only [mem_ofPred_eq,clearLeg,mem_union,mem_compl_iff,mem_image,Prod.exists,mem_preimage,F]
  constructor
  · intro h
    rcases lt_or_ge p.1 0 with neg|pos
    · exact Or.inl neg
    right
    rintro ⟨q,w,r,a,rfl⟩
    exact a (h _ ⟨mul_nonneg r.property.1 pos,mul_le_of_le_one_left pos r.property.2⟩)
  · intro h s hs
    have pn := hs.1.trans hs.2
    have no := h.resolve_left pn.not_gt
    by_contra out
    obtain ⟨u,hu,eq⟩ : ∃ u ∈ Y, u*p.1 = s := by
      rcases pn.eq_or_lt with z|z
      · exact ⟨0,left_mem_Icc.mpr zero_le_one,by linarith [hs.1,hs.2]⟩
      exact ⟨s/p.1,⟨div_nonneg hs.1 pn,(div_le_one z).mpr hs.2⟩,div_mul_cancel₀ _ z.ne'⟩
    exact no ⟨p.1,p.2,⟨u,hu⟩,by simpa [eq] using out,rfl⟩

theorem joint_deficit (f : ReversibleFlow k G φ) (cg : ContDiff ℝ 1 G)
    (op : IsOpen U) (h : ℝ) (n : ℕ) :
    Measurable (fun p : ℝ × Phase => deficit φ U h n p.1 p.2) := by
  have m : Measurable (turns φ U h n) := by
    rw [show turns φ U h n = (fun _ => (1:ℝ)) - portion φ U h n by ext; simp [portion] ]
    exact (measurable_const (a := (1:ℝ))).sub (portion_measurable f cg op h n)
  exact Measurable.ite (clear_joint f op).measurableSet
    (m.comp (f.joint.comp (continuous_fst.neg.prodMk continuous_snd)).measurable)
    measurable_const

theorem joint_fraction (f : ReversibleFlow k G φ) (cg : ContDiff ℝ 1 G)
    (op : IsOpen U) (h : ℝ) :
    Measurable (fun y : (ℝ × Space) × Space => fractionAt φ U h y.1.1 y.1.2 y.2) := by
  have m : Measurable (fun y : (ℝ × Phase) × ℕ => deficit φ U h y.2 y.1.1 y.1.2) :=
    measurable_from_prod_countable_left (joint_deficit f cg op h)
  have d : Measurable (fun y : (ℝ × Space) × Space => ⌊y.1.1/h⌋₊) :=
    (show Monotone (fun x : ℝ => ⌊x⌋₊) from fun _ _ le => Nat.floor_mono le).measurable.comp
      (measurable_fst.fst.div_const h)
  have cast := (measurable_of_countable (fun i : ℕ => (i:ℝ))).comp d
  exact measurable_const.sub (m.comp
    (((measurable_fst.fst.sub (cast.mul_const h)).prodMk
      (phase_measurable.comp (measurable_fst.snd.prodMk measurable_snd))).prodMk d))

theorem energy_measurable (f : ReversibleFlow k G φ) (cg : ContDiff ℝ 1 G)
    (op : IsOpen U) (D : Set Space) (h ρ : ℝ) {β : ℝ} (pb : 0 < β) :
    Measurable (energyAt φ U D h β ρ centered) := by
  let _ : IsFiniteMeasure (velocityLaw β false) :=
    ⟨lt_top_iff_ne_top.mpr (velocity_total pb false).1⟩
  let a := fun y : ℝ × Space => fractionAt φ U h y.1 y.2
  have m := joint_fraction f cg op h
  have num : Measurable (fun y => number β (a y)) :=
    m.stronglyMeasurable.integral_prod_right.measurable
  have mom : Measurable (fun y => momentum β (a y)) :=
    (m.smul measurable_snd).stronglyMeasurable.integral_prod_right.measurable
  have d : Measurable (fun y => drift β (a y)) := num.inv.smul mom
  have c : Measurable (fun y => centered β (a y)) :=
    (m.mul ((measurable_snd.sub (d.comp measurable_fst)).norm.pow_const 2)).stronglyMeasurable.integral_prod_right.measurable
  exact measurable_const.mul
    (c.stronglyMeasurable.integral_prod_right (ν := volume.restrict D)).measurable

end Flights
end Persist
end PlasmaLean.Circular.Construction.Flow
