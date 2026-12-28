/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelAnnuliPiece

/-! # Four compact injective pieces of an embedded doubly periodic surface -/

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


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel



open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Metric
namespace ConeGeometry


private def box (a b : ℝ) : Set Plane := Icc a (a+π) ×ˢ Icc b (b+π)

private theorem box_compact (a b : ℝ) : IsCompact (box a b) :=
  isCompact_Icc.prod isCompact_Icc

private theorem half_period {a x : ℝ} {m : ℤ} (u : x ∈ Icc a (a+π))
    (v : x+2*π*m ∈ Icc a (a+π)) : m = 0 := by
  rcases lt_trichotomy m 0 with l|e|g
  · have w : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    linarith [u.2,v.1,mul_le_mul_of_nonneg_left w pi_pos.le,pi_pos]
  · exact e
  · have w : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    linarith [u.1,v.2,mul_le_mul_of_nonneg_left w pi_pos.le,pi_pos]

private theorem box_inj {R z : ℝ → ℝ → ℝ} (h : EmbeddedTorus R z) (a b : ℝ) :
    InjOn (torusMap R z) (box a b) := by
  intro x hx y hy e
  obtain ⟨m,n,rfl⟩ := h.injective x y e
  have i : m = 0 := half_period hx.1 hy.1
  have j : n = 0 := half_period hx.2 hy.2
  simp [i,j]

private theorem box_cover : angularCell ⊆
    (box 0 0 ∪ box 0 π) ∪ (box π 0 ∪ box π π) := by
  rintro x ⟨⟨a,b⟩,⟨c,d⟩⟩
  by_cases i : x.1 ≤ π <;> by_cases j : x.2 ≤ π
  · exact Or.inl (Or.inl ⟨⟨a,by linarith⟩,⟨c,by linarith⟩⟩)
  · exact Or.inl (Or.inr ⟨⟨a,by linarith⟩,⟨le_of_not_ge j,by linarith⟩⟩)
  · exact Or.inr (Or.inl ⟨⟨le_of_not_ge i,by linarith⟩,⟨c,by linarith⟩⟩)
  · exact Or.inr (Or.inr ⟨⟨le_of_not_ge i,by linarith⟩,⟨le_of_not_ge j,by linarith⟩⟩)

private theorem band_union {F : Plane → Space} (c : ContDiff ℝ 2 F)
    {A B W : Set Plane} (a : IsCompact A) (b : IsCompact B) (m : MeasurableSet W) :
    (∫ y in (A ∪ B) ∩ W, faceJac F y ∂cellMeasure) ≤
      (∫ y in A ∩ W, faceJac F y ∂cellMeasure) + ∫ y in B ∩ W, faceJac F y ∂cellMeasure := by
  have i := cell_integrable (continuous_area c)
  have p (y) : 0 ≤ faceJac F y := Real.sqrt_nonneg _
  have sub : (A ∪ B) ∩ W ⊆ (A ∩ W) ∪ ((B ∩ W) \ (A ∩ W)) := by grind
  have l := setIntegral_mono_set i.integrableOn (ae_of_all _ p) (Eventually.of_forall sub)
  rw [setIntegral_union disjoint_sdiff_right
    ((b.measurableSet.inter m).diff (a.measurableSet.inter m)) i.integrableOn i.integrableOn] at l
  exact l.trans (add_le_add_right
    (setIntegral_mono_set i.integrableOn (ae_of_all _ p) (Eventually.of_forall sdiff_subset)) _)

/-- The number of pieces is independent of the open cover used
in `piece_price` and of the shape and winding strength of the torus. -/
theorem fixed_price {R z : ℝ → ℝ → ℝ} (h : EmbeddedTorus R z) (S : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ X : Space, ∀ a b : ℝ, a ≤ b → b ≤ S^2/L^2 →
      (∫ y in band (torusMap R z) X a b, faceJac (torusMap R z) y ∂cellMeasure) ≤
        4 * price * (b-a) := by
  have c := h.toPeriodicC2Torus.contDiff_torusMap
  have j (s t : ℝ) := piece_price c h.immersion (box_compact s t) (box_inj h s t) S
  filter_upwards [j 0 0,j 0 π,j π 0,j π π] with L w x y z' X a b ab sb
  let W := band (torusMap R z) X a b
  have m : MeasurableSet W := by
    have cf := c.continuous
    exact (show Continuous (fun y => ‖torusMap R z y-X‖^2) by fun_prop).measurable measurableSet_Ioc
  have sub : W ≤ᵐ[cellMeasure] ((box 0 0 ∪ box 0 π) ∪ (box π 0 ∪ box π π)) ∩ W := by
    rw [cellMeasure,Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with t ht e
    exact ⟨box_cover ⟨Ioc_subset_Icc_self ht.1,Ioc_subset_Icc_self ht.2⟩,e⟩
  have pos (t) : 0 ≤ faceJac (torusMap R z) t := Real.sqrt_nonneg _
  have k (s) := (box_compact s 0).union (box_compact s π)
  refine (setIntegral_mono_set (cell_integrable (continuous_area c)).integrableOn
    (ae_of_all _ pos) sub).trans ((band_union c (k 0) (k π) m).trans ?_)
  have r (s) := band_union c (box_compact s 0) (box_compact s π) m
  refine (add_le_add (r 0) (r π)).trans ?_
  refine (add_le_add (add_le_add (w X a b ab sb) (x X a b ab sb))
    (add_le_add (y X a b ab sb) (z' X a b ab sb))).trans ?_
  exact le_of_eq (by ring)


end ConeGeometry
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
