/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnProjectTest
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeakDisk

/-! # Pairing opposite transverse coordinates under the spacetime integral -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

/-- At opposite points the transverse derivative of the radial cutoff
has opposite signs. Pair first, so only the integrability of the original
tested term is needed. -/
theorem disk_pair {f : Tangent → ℝ} {a : ℝ} (i : Integrable f)
    (e : ∀ᵐ v, f v + f (-v) = diskBump.normed volume v * (2*a)) :
    (∫ v, f v) = a := by
  have j := integral_congr_ae e
  rw [integral_add i i.comp_neg,integral_neg_eq_self f,
    integral_mul_const,diskBump.integral_normed] at j
  linarith

theorem paired_project {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [SFinite μ] {η : Measure Y} {F : X × Tangent → Y}
    (p : MeasurePreserving F (μ.prod volume) η) {f : Y → ℝ} {a : X → ℝ}
    (i : Integrable f η)
    (e : ∀ᵐ z ∂μ, ∀ᵐ v : Tangent, f (F (z,v)) + f (F (z,-v)) =
      diskBump.normed volume v * (2*a z)) :
    Integrable a μ ∧ (∫ x, f x ∂η) = (∫ z, a z ∂μ) := by
  have j := p.integrable_comp_of_integrable i
  have b : (fun z => ∫ v, (f ∘ F) (z,v)) =ᵐ[μ] a := by
    filter_upwards [e,j.prod_right_ae] with z u r
    exact disk_pair r u
  refine ⟨j.integral_prod_left.congr b,?_⟩
  have k := integral_map p.measurable.aemeasurable
    (f:=f) (by rw [p.map_eq]; exact i.aestronglyMeasurable)
  rw [p.map_eq] at k
  exact k.trans ((integral_prod _ j).trans (integral_congr_ae b))

def liftPoint (u : (ℝ × ℝ) × Tangent) := (u.1.1,stack u.2 u.1.2)

theorem strip_proj (T : ℝ) :
    MeasurePreserving liftPoint ((Planar.slab T).prod volume) (strip T) :=
  cylinder_preserving T

theorem Balance3.project {T : ℝ} {k₃ s₃ : ℝ × Space → ℝ} {i₃ : Space → ℝ}
    {k s : ℝ × ℝ → ℝ} {i : ℝ → ℝ} (v : Balance3 T k₃ i₃ s₃)
    (hk : ∀ᵐ z ∂Planar.slab T, ∀ᵐ w : Tangent,
      k₃ (liftPoint (z,w)) + k₃ (liftPoint (z,-w)) = diskBump.normed volume w * (2*k z))
    (hi : ∀ᵐ z, ∀ᵐ w : Tangent,
      i₃ (stack w z) + i₃ (stack (-w) z) = diskBump.normed volume w * (2*i z))
    (hs : ∀ᵐ z ∂Planar.slab T, ∀ᵐ w : Tangent,
      s₃ (liftPoint (z,w)) + s₃ (liftPoint (z,-w)) = diskBump.normed volume w * (2*s z)) :
    Kinetic.Balance T k i s := by
  have : SFinite (Planar.slab T) := by unfold Planar.slab; infer_instance
  obtain ⟨ik,ek⟩ := paired_project (strip_proj T) v.kinetic hk
  obtain ⟨ii,ei⟩ := paired_project (a:=i)
    (stack_preserving.comp Measure.measurePreserving_swap) v.initial hi
  obtain ⟨is,es⟩ := paired_project (strip_proj T) v.source hs
  exact ⟨ik,ii,is,by rw [← ek,← ei,← es,v.eq]⟩

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
