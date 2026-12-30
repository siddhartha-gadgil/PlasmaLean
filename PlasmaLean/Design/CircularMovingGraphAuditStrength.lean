/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCoreStrength
public import PlasmaLean.Design.CircularMovingGraphWallBeta

/-! # Circle variation and volume beta for bounded measurable plasma fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology

namespace StrengthAudit

/-- Only the trace of the reference strength is used. In particular no field
equations or trace regularity on either boundary enter this estimate. -/
theorem circle_gap {B₀ B : Space → Space} {l : ℝ} (pl : 0 < l)
    (axis : ∀ t, ‖B₀ (circle t)‖ = l * (2 - cos t))
    (close : ∀ t, ‖B (circle t) - B₀ (circle t)‖ < l/4) :
    (∀ t, |‖B (circle t)‖/l - (2 - cos t)| < 1/4) ∧
    ‖B (circle 0)‖ ≠ ‖B (circle π)‖ ∧ B (circle 0) ≠ 0 := by
  have h (t) := (abs_norm_sub_norm_le _ _).trans_lt (close t)
  have a (t) : |‖B (circle t)‖/l - (2 - cos t)| < 1/4 := by
    have f := h t
    rw [axis] at f
    rw [div_sub' pl.ne',abs_div,abs_of_pos pl,div_lt_iff₀ pl]
    linarith
  have u := abs_lt.mp (a 0)
  have v := abs_lt.mp (a π)
  rw [cos_zero] at u
  rw [cos_pi] at v
  refine ⟨a,fun k => ?_,fun k => ?_⟩
  · rw [k] at u
    linarith
  · rw [k,norm_zero,zero_div] at u
    linarith

/-- The field need be continuous only on the inner open cell. Measurability
and boundedness are needed solely on the plasma, even only almost everywhere. -/
theorem beta {D₁ D₂ : Set Space} {B : Space → Space} {μ p q : ℝ}
    (hp : 0 < μ) (pp : 0 < p) (pq : 0 < q) (j : D₁ ⊆ D₂)
    (o : IsOpen D₁) (u : IsOpen D₂) (k : Bornology.IsBounded D₂)
    (m : AEStronglyMeasurable B (volume.restrict D₂))
    (b : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict D₂, ‖B x‖ ≤ M)
    (c : ContinuousOn B D₁) {x : Space} (h : x ∈ D₁) (n : B x ≠ 0) :
    PositiveVolumeBeta μ D₂ (D₁.piecewise (fun _ => p) (fun _ => q)) B := by
  let P := D₁.piecewise (fun _ => p) (fun _ => q)
  have pos (y) : 0 < P y := by
    by_cases e : y ∈ D₁
    · simpa [P,e] using pp
    simpa [P,e] using pq
  have : IsFiniteMeasure (volume.restrict D₂) :=
    isFiniteMeasure_restrict.mpr k.measure_lt_top.ne
  have a : Measurable P := Measurable.piecewise o.measurableSet measurable_const measurable_const
  have ip : IntegrableOn P D₂ volume := by
    refine Integrable.of_bound a.aestronglyMeasurable (max ‖p‖ ‖q‖) ?_
    filter_upwards with y
    by_cases e : y ∈ D₁ <;> simp [P,e]
  obtain ⟨M,kM⟩ := b
  have ib : IntegrableOn (fun y => ‖B y‖ ^ 2) D₂ volume := by
    refine Integrable.of_bound (m.norm.pow 2) (M^2) ?_
    filter_upwards [kM] with y r
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) r _
  refine ⟨hp,u.measurableSet,ip,ib,?_,?_⟩
  · apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall (fun y => (pos y).le)) ip).mpr
    exact (u.measure_pos volume ⟨x,j h⟩).trans_le
      (measure_mono fun y hy => ⟨(pos y).ne',hy⟩)
  · apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall (fun y => sq_nonneg ‖B y‖)) ib).mpr
    apply volume.measure_pos_of_mem_nhds (x:=x)
    have a := (c.continuousAt (o.mem_nhds h)).eventually_ne n
    filter_upwards [a,u.mem_nhds (j h)] with y r t
    exact ⟨pow_ne_zero 2 (norm_ne_zero_iff.mpr r),t⟩


/-- All three conclusions of the strength lemma. The last conjunct
records the positivity and finiteness of each integral separately. -/
theorem strength {D₁ D₂ : Set Space} {B B₀ : Space → Space} {μ p q l : ℝ}
    (hp : 0 < μ) (pp : 0 < p) (pq : 0 < q) (pl : 0 < l)
    (j : D₁ ⊆ D₂) (o : IsOpen D₁) (u : IsOpen D₂) (k : Bornology.IsBounded D₂)
    (inc : ∀ t, circle t ∈ D₁)
    (m : AEStronglyMeasurable B (volume.restrict D₂))
    (b : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict D₂, ‖B x‖ ≤ M) (c : ContinuousOn B D₁)
    (axis : ∀ t, ‖B₀ (circle t)‖ = l * (2 - cos t))
    (close : ∀ t, ‖B (circle t) - B₀ (circle t)‖ < l/4) :
    let P := D₁.piecewise (fun _ => p) (fun _ => q)
    (∀ t, |‖B (circle t)‖/l - (2 - cos t)| < 1/4) ∧
    ‖B (circle 0)‖ ≠ ‖B (circle π)‖ ∧
    0 < volumeBeta μ D₂ P B ∧ ENNReal.ofReal (volumeBeta μ D₂ P B) < ⊤ ∧
    PositiveVolumeBeta μ D₂ P B := by
  obtain ⟨a,g,n⟩ := circle_gap pl axis close
  have h := beta hp pp pq j o u k m b c (inc 0) n
  exact ⟨a,g,h.pos,ENNReal.ofReal_lt_top,h⟩

theorem given_reference {P : Poly} (hp : Seed.Fits P) {l : ℝ} (pl : 0 < l) (t : ℝ) :
    ‖(l • target P) (circle t)‖ = l * (2 - cos t) := by
  rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg pl.le,axis_strength hp]

end StrengthAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
