/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutFlux

/-! # From the weak local conservation law to a signed surface rate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace Cuts


variable {D W : Set Space} {M H : ℝ} {g : Space → ℝ}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

def testMass (g : Space → ℝ) (f : ℝ → Space → ℝ) (t : ℝ) :=
  ∫ x, g x * f t x

def testFlux (g : Space → ℝ) (J : ℝ → Space → Space) (t : ℝ) :=
  ∫ x, fderiv ℝ g x (J t x)

def mass (D : Set Space) (f : ℝ → Space → ℝ) (t : ℝ) := ∫ x in D, f t x

/-- The time-integrated distributional conservation law on W, evaluated
only on smooth compact spatial tests supported inside W. The flux and
source are uniformly bounded on time slices, up to spatial null sets. -/
structure Balance (W : Set Space) (H M : ℝ)
    (ρ S : ℝ → Space → ℝ) (J : ℝ → Space → Space) : Prop where
  duration : 0 ≤ H
  pos : 0 ≤ M
  measurable : Measurable (Function.uncurry S)
  current : Measurable (Function.uncurry J)
  density : ∀ t ∈ Icc (0:ℝ) H, Measurable (ρ t) ∧ ∀ᵐ x ∂volume.restrict W, ‖ρ t x‖ ≤ M
  source : ∀ t ∈ Icc (0:ℝ) H, ∀ᵐ x ∂volume.restrict W, ‖S t x‖ ≤ M
  flux : ∀ t ∈ Icc (0:ℝ) H, ∀ᵐ x ∂volume.restrict W, ‖J t x‖ ≤ M
  weak : ∀ g : Space → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ W →
    IntervalIntegrable (testFlux g J) volume 0 H ∧
    ∀ s ∈ Icc (0:ℝ) H, ∀ t ∈ Icc (0:ℝ) H,
      testMass g ρ t - testMass g ρ s =
        (∫ u in s..t, testMass g S u) + ∫ u in s..t, testFlux g J u

theorem mass_error (d : Regular D)
    {f : ℝ → Space → ℝ} {t : ℝ} (m : Measurable (f t))
    (b : ∀ᵐ x ∂volume.restrict D, ‖f t x‖ ≤ M)
    (c : Continuous g) (sg : tsupport g ⊆ D) (vg : ∀ x, g x ∈ Icc (0:ℝ) 1) :
    ‖mass D f t - testMass g f t‖ ≤ M * ∫ x in D, |1-g x| := by
  have i := IntegrableOn.of_bound (μ := volume) d.bd.measure_lt_top m.aestronglyMeasurable M b
  have j : IntegrableOn (fun x => g x * f t x) D := by
    exact i.bdd_mul c.aestronglyMeasurable (c := 1) (ae_of_all _ (fun x => by
      rw [Real.norm_of_nonneg (vg x).1]
      exact (vg x).2))
  have e : testMass g f t = ∫ x in D, g x * f t x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (mt (@sg x) hx),zero_mul])).symm
  have k : IntegrableOn (fun x => |1-g x|) D :=
    ((continuous_const.sub c).abs.continuousOn.integrableOn_compact
      d.bd.isCompact_closure).mono_set subset_closure
  rw [e,mass,← integral_sub i j,← integral_const_mul]
  refine norm_integral_le_of_norm_le (k.const_mul M) ?_
  filter_upwards [b] with x hx
  rw [← one_sub_mul,norm_mul,Real.norm_eq_abs,mul_comm M]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

/-- Every tested flux uses an integrable spatial representative. -/
theorem Balance.integrable_test (h : Balance W H M ρ S J) (d : Regular D)
    (sub : D ⊆ W) {t : ℝ} (ht : t ∈ Icc (0:ℝ) H)
    (c : ContDiff ℝ ∞ g) :
    IntegrableOn (fun x => fderiv ℝ g x (J t x)) D volume := by
  have k : IntegrableOn (fun x => ‖fderiv ℝ g x‖) D :=
    ((c.continuous_fderiv (by simp)).norm.continuousOn.integrableOn_compact
      d.bd.isCompact_closure).mono_set (subset_closure (s := D))
  have j : Measurable (J t) := h.current.comp (measurable_const.prodMk measurable_id)
  have a : Continuous (fun z : (Space →L[ℝ] ℝ) × Space => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have m : Measurable (fun x => fderiv ℝ g x (J t x)) :=
    a.measurable.comp ((c.continuous_fderiv (by simp)).measurable.prodMk j)
  refine (k.mul_const M).mono' m.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub (h.flux t ht)] with x hx
  exact ((fderiv ℝ g x).le_opNorm (J t x)).trans
    (mul_le_mul_of_nonneg_left hx (norm_nonneg _))

theorem flux_bound (d : Regular D) {t : ℝ}
    (b : ∀ᵐ x ∂volume.restrict D, ‖J t x‖ ≤ M)
    (c : ContDiff ℝ ∞ g) (sg : tsupport g ⊆ D) :
    ‖testFlux g J t‖ ≤ M * ∫ x in D, ‖fderiv ℝ g x‖ := by
  have k : IntegrableOn (fun x => ‖fderiv ℝ g x‖) D := ((c.continuous_fderiv (by simp)).norm.continuousOn.integrableOn_compact
    d.bd.isCompact_closure).mono_set (subset_closure (s := D))
  have e : testFlux g J t = ∫ x in D, fderiv ℝ g x (J t x) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [fderiv_of_notMem_tsupport ℝ (mt (@sg x) hx)]
      rfl)).symm
  rw [e,← integral_const_mul]
  refine norm_integral_le_of_norm_le (k.const_mul M) ?_
  filter_upwards [b] with x hx
  rw [mul_comm M]
  exact ((fderiv ℝ g x).le_opNorm (J t x)).trans
    (mul_le_mul_of_nonneg_left hx (norm_nonneg _))


private theorem timed {f : ℝ → ℝ} {s t : ℝ} (m : StronglyMeasurable f)
    (a : s ∈ Icc (0:ℝ) H) (b : t ∈ Icc (0:ℝ) H)
    (bound : ∀ x ∈ Icc (0:ℝ) H, ‖f x‖ ≤ M) : IntervalIntegrable f volume s t := by
  apply intervalIntegrable_iff.mpr
  refine IntegrableOn.of_bound measure_Ioc_lt_top m.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact bound x (uIcc_subset_Icc a b (Ioc_subset_Icc_self hx))

theorem Balance.source_int (h : Balance W H M ρ S J) (d : Regular D) (sub : D ⊆ W)
    {s t : ℝ} (a : s ∈ Icc (0:ℝ) H) (b : t ∈ Icc (0:ℝ) H) :
    IntervalIntegrable (mass D S) volume s t := by
  have m : StronglyMeasurable (mass D S) :=
    StronglyMeasurable.integral_prod_right h.measurable.stronglyMeasurable
  refine timed m a b (M := volume.real D * M) ?_
  intro x hx
  have k := (h.source x hx).filter_mono (ae_mono (Measure.restrict_mono sub le_rfl))
  have i := norm_integral_le_of_norm_le (integrableOn_const (C := M)
    (d.bd.measure_lt_top (μ := volume)).ne) k
  simpa only [mass,setIntegral_const,smul_eq_mul] using i

private theorem Balance.test_int (h : Balance W H M ρ S J) (d : Regular D) (sub : D ⊆ W)
    {s t : ℝ} (a : s ∈ Icc (0:ℝ) H) (b : t ∈ Icc (0:ℝ) H)
    (c : Continuous g) (sg : tsupport g ⊆ D) (vg : ∀ x, g x ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (testMass g S) volume s t := by
  have m : StronglyMeasurable (testMass g S) :=
    StronglyMeasurable.integral_prod_right
      ((c.measurable.comp measurable_snd).mul h.measurable).stronglyMeasurable
  refine timed m a b (M := volume.real D * M) ?_
  intro x hx
  have k := (h.source x hx).filter_mono (ae_mono (Measure.restrict_mono sub le_rfl))
  have e : testMass g S x = ∫ y in D, g y * S x y :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport (mt (@sg y) hy),zero_mul])).symm
  rw [e,← smul_eq_mul,← setIntegral_const]
  refine norm_integral_le_of_norm_le (integrableOn_const (C := M)
    (d.bd.measure_lt_top (μ := volume)).ne) ?_
  filter_upwards [k] with y hy
  rw [norm_mul,Real.norm_of_nonneg (vg y).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (vg y).2).trans hy


/-- Cumulative outward transfer. The next theorem identifies its increments
as limits of actual signed flux measurements against smooth inner cutoffs. -/
def exported (D : Set Space) (ρ S : ℝ → Space → ℝ) (t : ℝ) :=
  mass D ρ 0 - mass D ρ t + ∫ u in (0:ℝ)..t, mass D S u

theorem Balance.approx (h : Balance W H M ρ S J) (d : Regular D) (sub : D ⊆ W)
    (c : ContDiff ℝ ∞ g) (kg : HasCompactSupport g)
    (sg : tsupport g ⊆ D) (vg : ∀ x, g x ∈ Icc (0:ℝ) 1)
    {s t : ℝ} (a : s ∈ Icc (0:ℝ) H) (b : t ∈ Icc (0:ℝ) H) :
    |exported D ρ S t - exported D ρ S s + ∫ u in s..t, testFlux g J u| ≤
      (2+|t-s|) * (M * ∫ x in D, |1-g x|) := by
  have zero : (0:ℝ) ∈ Icc 0 H := ⟨le_rfl,h.duration⟩
  have bound (r) (hr : r ∈ Icc (0:ℝ) H) :=
    mass_error d (h.density r hr).1
      ((h.density r hr).2.filter_mono (ae_mono (Measure.restrict_mono sub le_rfl)))
      c.continuous sg vg
  have y := bound t b
  have z := bound s a
  rw [Real.norm_eq_abs] at y z
  have e := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
    (C := M * ∫ x in D, |1-g x|) (f := fun u => mass D S u - testMass g S u) (by
      intro u hu
      have r := uIcc_subset_Icc a b (Ioc_subset_Icc_self hu)
      exact mass_error d (h.measurable.comp (measurable_const.prodMk measurable_id))
        ((h.source u r).filter_mono (ae_mono (Measure.restrict_mono sub le_rfl)))
        c.continuous sg vg)
  rw [intervalIntegral.integral_sub (h.source_int d sub a b)
    (h.test_int d sub a b c.continuous sg vg),Real.norm_eq_abs] at e
  have w := (h.weak _ c kg (sg.trans sub)).2 s a t b
  have l := intervalIntegral.integral_interval_sub_left
    (h.source_int d sub zero b) (h.source_int d sub zero a)
  unfold exported
  rw [abs_le] at y z e ⊢
  constructor <;> linarith

end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
