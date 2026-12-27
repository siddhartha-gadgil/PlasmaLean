/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKatoUncut

/-! # Removing the fixed-width errors in the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

variable {T R A : ℝ} {χ : ℝ → Y → ℝ} {K : Set Y} {φ : ℝ × ℝ → ℝ} {ρ : Space → ℝ}

def phaseOf (f : ℝ → Y → ℝ) (z : Front.Phase) := f z.1.1 (z.1.2,z.2)

theorem reorder {F : ℝ → Y → ℝ} (k : IsCompact K) (f : Confined T F)
    (o : ∀ t x, x ∉ K → F t x = 0) (z : ∀ t x, x.2 ∉ ball (0:Space) R → F t x = 0) :
    Integrable (phaseOf F) (Front.region T R) ∧
      (∫ y, phaseOf F y ∂Front.region T R) = ∫ t in Ioc 0 T, ∫ x, F t x := by
  have h := f.joint k (fun t _ => o t)
  have j := measurePreserving_prodAssoc (volume.restrict (Ioc 0 T))
    (volume : Measure ℝ) (volume : Measure Space)
  have e : Integrable (phaseOf F) ((Planar.slab T).prod volume) :=
    j.integrable_comp_of_integrable h
  have a : (∫ y, phaseOf F y ∂(Planar.slab T).prod volume) =
      ∫ t in Ioc 0 T, ∫ x, F t x :=
    (j.integral_comp (MeasurableEquiv.measurableEmbedding _) (Function.uncurry F)).trans
      (integral_prod _ h)
  have : SFinite (Planar.slab T) := by unfold Planar.slab; infer_instance
  have b : Front.region T R = ((Planar.slab T).prod (volume : Measure Space)).restrict
      (univ ×ˢ ball (0:Space) R) := by rw [← Measure.prod_restrict,Measure.restrict_univ]; rfl
  rw [b]
  refine ⟨e.restrict,?_⟩
  apply Eq.trans _ a
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  exact z _ _ (fun v => hy ⟨mem_univ _,v⟩)

theorem start_cost {X : Y → ℝ} (x : Integrable (fun y => χ 0 y * X y))
    (p : Continuous φ) (m : Continuous ρ) (op : ∃ C, ∀ z, C < |z| → φ (0,z) = 0)
    (q : ∀ y, χ 0 y * X y ≤ A * (φ (0,y.1) *
      (ball (0:Space) R).indicator ρ y.2)) :
    (∫ y, χ 0 y * X y) ≤ A * (∫ z : ℝ, φ (0,z)) * ∫ p in ball (0:Space) R, ρ p := by
  obtain ⟨C,h⟩ := op
  have t : Integrable (fun z : ℝ => φ (0,z)) :=
    (p.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℝ) C)
        (fun z hz => mem_closedBall_zero_iff.mpr
          (le_of_not_gt (fun l => hz (h z (by rwa [← Real.norm_eq_abs]))))))
  have j : IntegrableOn ρ (ball (0:Space) R) := (m.continuousOn.integrableOn_compact
    (isCompact_closedBall (0:Space) R)).mono_set ball_subset_closedBall
  apply (integral_mono x ((t.mul_prod (j.integrable_indicator measurableSet_ball)).const_mul A) q).trans_eq
  rw [integral_const_mul,Measure.volume_eq_prod,integral_prod_mul (fun z => φ (0,z)),integral_indicator measurableSet_ball,
    mul_assoc]

theorem residual_cost {F : Front.Phase → ℝ} (f : Integrable F (Front.region T R))
    (p : Continuous φ) (m : Continuous ρ) (op : ∃ C, ∀ t ∈ Icc 0 T, ∀ z, C < |z| → φ (t,z) = 0)
    (q : ∀ᵐ y ∂Front.region T R, F y ≤ A * (φ y.1 * ρ y.2)) :
    (∫ y, F y ∂Front.region T R) ≤ A * (∫ z, φ z ∂Planar.slab T) * ∫ p in ball (0:Space) R, ρ p := by
  obtain ⟨C,h⟩ := op
  have t : Integrable φ (Planar.slab T) := by
    let S := Icc 0 T ×ˢ closedBall (0:ℝ) C
    have k : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
    have : SFinite (Planar.slab T) := by unfold Planar.slab; infer_instance
    have g : IntegrableOn φ S (Planar.slab T) :=
      (p.continuousOn.integrableOn_compact (μ:=volume) k).mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl)
    refine (g.integrable_indicator k.measurableSet).congr ?_
    filter_upwards [Line.slab_interior T] with y hy
    by_cases a : y ∈ S
    · exact indicator_of_mem a _
    rw [indicator_of_notMem a,h _ (Ioo_subset_Icc_self hy)]
    exact lt_of_not_ge fun l => a ⟨Ioo_subset_Icc_self hy,
      mem_closedBall_zero_iff.mpr (by rwa [Real.norm_eq_abs])⟩
  have j : IntegrableOn ρ (ball (0:Space) R) := (m.continuousOn.integrableOn_compact
    (isCompact_closedBall (0:Space) R)).mono_set ball_subset_closedBall
  apply (integral_mono_ae f ((t.mul_prod j).const_mul A) q).trans_eq
  have : SFinite (Planar.slab T) := by unfold Planar.slab; infer_instance
  rw [integral_const_mul,Front.region,integral_prod_mul,mul_assoc]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
