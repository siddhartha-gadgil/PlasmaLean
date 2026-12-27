/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelDaughterLipschitz

/-! # Square integral under bounded compression -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

variable {Z : Type} [MeasurableSpace Z] {ζ : Measure Z} {T : Z → Space}
    {w v : Z → ℝ} {C : ℝ}

/-- A bounded, nonnegative and integrable weight on the event space. -/
structure Weight (ζ : Measure Z) (w : Z → ℝ) : Prop where
  meas : Measurable w
  nonneg : ∀ᵐ z ∂ζ, 0 ≤ w z
  finite : Integrable w ζ
  bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ z ∂ζ, ‖w z‖ ≤ K

/-- The same properties hold for the daughter output density. -/
theorem Weight.transport (h : Weight ζ w) (m : Measurable T)
    (p : 0 ≤ C) (b : ζ.map T ≤ ENNReal.ofReal C • volume) :
    IsFiniteMeasure (Emitter.cloud ζ T w) ∧ Emitter.cloud ζ T w ≪ volume ∧
    Weight volume (birthDensity (Emitter.cloud ζ T w)) := by
  let : IsFiniteMeasure (ζ.withDensity (fun z => ENNReal.ofReal (w z))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal h.finite h.nonneg]
    exact ENNReal.ofReal_lt_top
  let fin : IsFiniteMeasure (Emitter.cloud ζ T w) := Measure.isFiniteMeasure_map _ _
  have a := birth_population (Emitter.cloud ζ T w)
  obtain ⟨K,u,t⟩ := h.bound
  have l : Emitter.cloud ζ T w ≤ ENNReal.ofReal (K*C) • volume := by
    have k : ∀ᵐ z ∂ζ, ENNReal.ofReal (w z) ≤ ENNReal.ofReal K :=
      t.mono fun _ hx => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hx)
    refine le_trans (Measure.map_mono (withDensity_mono k) m) ?_
    rw [withDensity_const,Measure.map_smul _ m.aemeasurable,ENNReal.ofReal_mul u,← smul_smul]
    exact _root_.smul_le_smul_left _ b
  refine ⟨fin,(Measure.absolutelyContinuous_of_le l).trans
    (Measure.AbsolutelyContinuous.rfl.smul_left _),a.meas,a.nonneg,a.finite,
    K*C,mul_nonneg u p,?_⟩
  filter_upwards [birth_bound (mul_nonneg u p) l] with x hx
  exact (Real.norm_of_nonneg hx.1).le.trans hx.2

/-- A difference of two bounded integrable event weights is still bounded. -/
theorem Weight.diff_bound (h : Weight ζ w) (k : Weight ζ v) :
    ∃ M : ℝ, ∀ᵐ z ∂ζ, ‖w z - v z‖ ≤ M := by
  obtain ⟨A,_,a⟩ := h.bound
  obtain ⟨B,_,b⟩ := k.bound
  exact ⟨A+B,(a.and b).mono fun _ t =>
    (norm_sub_le _ _).trans (add_le_add t.1 t.2)⟩

/-- Square integrability of the difference follows from integrability and
the two essential bounds. -/
theorem Weight.diff_sq (h : Weight ζ w) (k : Weight ζ v) :
    Integrable (fun z => (w z - v z)^2) ζ := by
  obtain ⟨M,u⟩ := h.diff_bound k
  simp only [sq]
  exact (h.finite.sub k.finite).mul_bdd (h.meas.sub k.meas).aestronglyMeasurable u

/-- Pull back a square through the arbitrary measurable outcome. -/
theorem pull_square (m : Measurable T) (p : 0 ≤ C)
    (b : ζ.map T ≤ ENNReal.ofReal C • volume)
    {D : Space → ℝ} (d : Measurable D) (i : Integrable (fun x => D x ^ 2) volume) :
    Integrable (fun z => D (T z) ^ 2) ζ ∧
    (∫ z, D (T z) ^ 2 ∂ζ) ≤ C * ∫ x, D x ^ 2 := by
  have s := i.smul_measure (c := ENNReal.ofReal C) ENNReal.ofReal_ne_top
  have a : Measurable (fun x => D x ^ 2) := d.pow_const 2
  refine ⟨(integrable_map_measure a.aestronglyMeasurable m.aemeasurable).mp
    (s.mono_measure b),?_⟩
  have r := integral_mono_measure b (ae_of_all _ fun _ => sq_nonneg _) s
  rw [integral_map m.aemeasurable a.aestronglyMeasurable,
    integral_smul_measure,ENNReal.toReal_ofReal p,smul_eq_mul] at r
  exact r

/-- The square of the difference is exactly its dual pairing upstairs.
This also establishes integrability of the pairing before applying Young's inequality. -/
theorem Weight.square_pairing (h : Weight ζ w) (k : Weight ζ v) (m : Measurable T)
    (p : 0 ≤ C) (b : ζ.map T ≤ ENNReal.ofReal C • volume) :
    let D := birthDensity (Emitter.cloud ζ T w) - birthDensity (Emitter.cloud ζ T v)
    Integrable (fun z => D (T z) * (w z - v z)) ζ ∧
    (∫ x, D x ^ 2) = ∫ z, D (T z) * (w z - v z) ∂ζ := by
  intro D
  obtain ⟨uw,aw,iw⟩ := h.transport m p b
  obtain ⟨uv,av,iv⟩ := k.transport m p b
  obtain ⟨M,r⟩ := iw.diff_bound iv
  have d : Measurable D := iw.meas.sub iv.meas
  have a : ζ.map T ≪ volume := (Measure.absolutelyContinuous_of_le b).trans
    (Measure.AbsolutelyContinuous.rfl.smul_left _)
  have u : ∀ᵐ z ∂ζ, ‖D (T z)‖ ≤ M := ae_of_ae_map m.aemeasurable (a.ae_le r)
  have sw := h.finite.bdd_mul (d.comp m).aestronglyMeasurable u
  have sv := k.finite.bdd_mul (d.comp m).aestronglyMeasurable u
  simp only [Function.comp_apply] at sw sv
  simp_rw [mul_sub]
  refine ⟨sw.sub sv,?_⟩
  rw [integral_sub sw sv,← Emitter.cloud_test m h.meas h.nonneg d,
    ← Emitter.cloud_test m k.meas k.nonneg d,← birth_test aw,← birth_test av,
    ← integral_sub (iw.finite.mul_bdd d.aestronglyMeasurable r)
      (iv.finite.mul_bdd d.aestronglyMeasurable r)]
  exact integral_congr_ae (ae_of_all _ fun _ => by simp only [D,Pi.sub_apply]; ring)

/-- The power of the compression constant is one on squared norms.
No pointwise comparison of individual preimages is required. -/
theorem Weight.transport_square (h : Weight ζ w) (k : Weight ζ v) (m : Measurable T)
    (p : 0 < C) (b : ζ.map T ≤ ENNReal.ofReal C • volume) :
    (∫ x, (birthDensity (Emitter.cloud ζ T w) x - birthDensity (Emitter.cloud ζ T v) x)^2)
      ≤ C * ∫ z, (w z - v z)^2 ∂ζ := by
  let D := birthDensity (Emitter.cloud ζ T w) - birthDensity (Emitter.cloud ζ T v)
  have u := (h.transport m p.le b).2.2
  have t := (k.transport m p.le b).2.2
  have d : Measurable D := u.meas.sub t.meas
  obtain ⟨i,e⟩ := h.square_pairing k m p.le b
  obtain ⟨j,a⟩ := pull_square m p.le b d (u.diff_sq t)
  have z := integral_mono (i.const_mul (2*C)) (j.add ((h.diff_sq k).const_mul (C^2)))
    (fun y => by
      dsimp only [Pi.add_apply,D]
      linarith only [sq_nonneg (D (T y) - C * (w y - v y))])
  simp only [Pi.add_apply] at z
  rw [integral_const_mul,← e,integral_add j ((h.diff_sq k).const_mul _),
    integral_const_mul] at z
  change (∫ x, D x ^ 2) ≤ _
  exact (mul_le_mul_iff_right₀ p).mp (by unfold D at *; linarith only [a,z])

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
