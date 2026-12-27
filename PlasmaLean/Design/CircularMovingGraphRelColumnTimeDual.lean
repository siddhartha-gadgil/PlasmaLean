/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTimePrimitive

/-! # Recovering the two coefficients of a weak time equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

/-- Dual evolution on the product strip for a fixed phase probe.
The coefficients include the spatial test function. -/
def Dual (T x : ℝ) (f r : ℝ × ℝ → ℝ) : Prop :=
  ∀ a g : ℝ → ℝ, Continuous g → (∀ t, HasDerivAt a (-g t) t) → a T = 0 →
    Integrable (fun z => f z * g z.1 - r z * a z.1) (Planar.slab T) ∧
    (∫ z, f z * g z.1 - r z * a z.1 ∂Planar.slab T) = x * a 0

variable {T x : ℝ} {f r h : ℝ × ℝ → ℝ}

/-- Two polynomials suffice to separate the measurable coefficients, even
when the test is constrained to vanish at the terminal time. -/
theorem Dual.measurable (d : Dual T x f r) :
    AEStronglyMeasurable f (Planar.slab T) ∧ AEStronglyMeasurable r (Planar.slab T) := by
  let u (z : ℝ × ℝ) := T-z.1
  let l (z : ℝ × ℝ) := f z * 1 - r z * u z
  let q (z : ℝ × ℝ) := f z * (2*u z) - r z * (u z)^2
  have du (s : ℝ) : HasDerivAt (fun t => T-t) (-1) s := (hasDerivAt_id' s).const_sub T
  have ml : AEStronglyMeasurable l (Planar.slab T) :=
    (d (fun t => T-t) (fun _ => 1) continuous_const du (sub_self _)).1.aestronglyMeasurable
  have mq : AEStronglyMeasurable q (Planar.slab T) :=
    (d (fun t => (T-t)^2) (fun t => 2*(T-t)) (by fun_prop) (fun t => by
      convert (du t).pow 2 using 1
      norm_num) (by simp)).1.aestronglyMeasurable
  have mu : AEStronglyMeasurable u (Planar.slab T) :=
    (continuous_const.sub continuous_fst).aestronglyMeasurable
  have mr : AEStronglyMeasurable r (Planar.slab T) := by
    have m2 : AEStronglyMeasurable (fun _ => (2:ℝ)) (Planar.slab T) := aestronglyMeasurable_const
    have mb := (mq.sub ((m2.mul mu).mul ml)).aemeasurable
    apply (mb.div ((mu.mul mu).aemeasurable)).aestronglyMeasurable.congr
    filter_upwards [Line.slab_interior T] with z hz
    have ne : u z ≠ 0 := (sub_pos.mpr hz.2).ne'
    simp only [Pi.div_apply,Pi.sub_apply,Pi.mul_apply,l,q]
    field_simp
    ring
  refine ⟨(ml.add (mr.mul mu)).congr (ae_of_all _ fun z => ?_),mr⟩
  simp [l]


theorem Dual.integrable (d : Dual T x f r)
    (i : Integrable h (Planar.slab T))
    (b : ∀ᵐ z ∂Planar.slab T, ‖f z‖ ≤ h z ∧ ‖r z‖ ≤ h z) :
    Integrable f (Planar.slab T) ∧ Integrable r (Planar.slab T) :=
  ⟨i.mono' d.measurable.1 (b.mono fun _ u => u.1),
    i.mono' d.measurable.2 (b.mono fun _ u => u.2)⟩

def sectionMean (f : ℝ × ℝ → ℝ) (t : ℝ) := ∫ z, f (t,z)

theorem time_weight (i : Integrable f (Planar.slab T)) {g : ℝ → ℝ} (c : Continuous g) :
    Integrable (fun z => f z * g z.1) (Planar.slab T) ∧
    (∫ z, f z * g z.1 ∂Planar.slab T) = ∫ t in Ioc 0 T, sectionMean f t * g t := by
  obtain ⟨C,u⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s:=Icc 0 T) c.continuousOn
  have j := i.mul_bdd (c.comp continuous_fst).aestronglyMeasurable
    (Line.slab_interior T |>.mono fun _ v => u _ (Ioo_subset_Icc_self v))
  refine ⟨j,?_⟩
  change Integrable (fun z => f z * g z.1) (Planar.slab T) at j
  rw [Planar.slab,integral_prod _ j]
  simp_rw [sectionMean,integral_mul_const]


theorem Dual.path (d : Dual T x f r) (p : 0 ≤ T) (i : Integrable f (Planar.slab T))
    (j : Integrable r (Planar.slab T)) :
    sectionMean f =ᵐ[volume.restrict (Ioc 0 T)] representative x (sectionMean r) := by
  apply rep_ae p i.integral_prod_left j.integral_prod_left
  intro g c
  have b := (d _ _ c (backward_deriv c T) (by simp [backward])).2
  obtain ⟨a,u⟩ := time_weight i c
  obtain ⟨l,v⟩ := time_weight j (backward_cont c T)
  rw [integral_sub a l,u,v] at b
  exact sub_eq_iff_eq_add.mp b

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
