/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionProbe

/-! # Time-integrated weak flux versus an exponential test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

variable {D W : Set Space} {M a b δ : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ} {X : Space}

/-- A zeroth-order term is bounded by the mass of the spatial probe. -/
theorem mass_bound {f : ℝ → Space → ℝ} {t : ℝ} (mw : MeasurableSet W)
    (i : Integrable g) (pos : ∀ x, 0 ≤ g x) (s : tsupport g ⊆ W)
    (h : ∀ᵐ x ∂volume.restrict W, ‖f t x‖ ≤ M) :
    |testMass g f t| ≤ (∫ x, g x) * M := by
  rw [testMass,← integral_mul_const,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (i.mul_const M)
  filter_upwards [(ae_restrict_iff' mw).mp h] with x hx
  rw [norm_mul,Real.norm_of_nonneg (pos x)]
  by_cases u : x ∈ W
  · exact mul_le_mul_of_nonneg_left (hx u) (pos _)
  rw [image_eq_zero_of_notMem_tsupport (mt (@s x) u),zero_mul,zero_mul]

/-- Endpoints and the time-integrated physical source combined. -/
theorem upper (op : IsOpen W) (h : Balance W 10 M ρ S J)
    (ha : a ∈ Icc (0:ℝ) 10) (hb : b ∈ Icc (0:ℝ) 10) (ab : a < b)
    (c : ContDiff ℝ ∞ g) (kg : HasCompactSupport g) (s : tsupport g ⊆ W)
    (pos : ∀ x, 0 ≤ g x) :
    (∫ t in a..b, testFlux g J t) ≤ (2+(b-a)) * ((∫ x, g x) * M) := by
  have i := c.continuous.integrable_of_hasCompactSupport (μ:=volume) kg
  have e := (h.weak g c kg s).2 a ha b hb
  have u := (abs_le.mp (mass_bound op.measurableSet i pos s (h.density b hb).2)).2
  have v := (abs_le.mp (mass_bound op.measurableSet i pos s (h.density a ha).2)).1
  have bnd : ‖∫ t in a..b, testMass g S t‖ ≤ (∫ x, g x) * M * |b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Real.norm_eq_abs]
    exact mass_bound op.measurableSet i pos s
      (h.source t (uIcc_subset_Icc ha hb (uIoc_subset_uIcc ht)))
  rw [Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ab)] at bnd
  linarith only [e,u,v,(abs_le.mp bnd).1]

/-- A one-sided flux floor on the entire support pays a factor k in
the weak derivative pairing. The exterior derivative may be arbitrarily large. -/
theorem lower_point (op : IsOpen W) (d : IsCompact D) (s : D ⊆ W)
    (h : Balance W 10 M ρ S J) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10)
    (m : ∀ᵐ x ∂volume.restrict W, (x ∈ D → δ ≤ ⟪X,J t x⟫) ∧ (x ∉ D → J t x = 0))
    (c : ContDiff ℝ ∞ g) (sg : tsupport g ⊆ W)
    (pos : ∀ x, 0 ≤ g x) {k : ℝ} (pk : 0 ≤ k)
    (e : ∀ x ∈ D, ∀ Y, fderiv ℝ g x Y = g x * (k * ⟪X,Y⟫)) :
    (∫ x in D, g x) * (k*δ) ≤ testFlux g J t := by
  have mx : Measurable (J t) := h.current.comp (measurable_const.prodMk measurable_id)
  have dc := c.continuous_fderiv (by simp)
  have i : IntegrableOn (fun x => fderiv ℝ g x (J t x)) D := by
    refine (((dc.norm.continuousOn.integrableOn_compact d).mul_const M)).mono' ?_ ?_
    · exact (show Measurable (fun x => fderiv ℝ g x (J t x)) by fun_prop).aestronglyMeasurable
    filter_upwards [ae_restrict_of_ae_restrict_of_subset s (h.flux t ht)] with x hx
    exact ((fderiv ℝ g x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have j : (∫ x in D, fderiv ℝ g x (J t x)) = testFlux g J t := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [(ae_restrict_iff' op.measurableSet).mp m] with x l hx
    by_cases w : x ∈ W
    · exact congrArg (fderiv ℝ g x) ((l w).2 hx) |>.trans (map_zero _)
    rw [fderiv_of_notMem_tsupport ℝ (mt (@sg x) w)]
    rfl
  rw [← j,← integral_mul_const]
  apply integral_mono_ae ((c.continuous.continuousOn.integrableOn_compact d).mul_const _) i
  filter_upwards [ae_restrict_mem d.measurableSet,
    ae_restrict_of_ae_restrict_of_subset s m] with x hx l
  rw [e x hx]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (l.1 hx) pk) (pos _)

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
