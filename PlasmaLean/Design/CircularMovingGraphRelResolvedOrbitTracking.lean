/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitUnit

/-! # Magnetic collars giving distances in metres rather than a chart norm -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open Forms Contract Design.RationalStellarator PolynomialField Vacuum
open Fields.QSRank
open scoped Classical

namespace Resolved.Orbit
open InnerProductSpace

variable {K : Plane → Space} {R Z : ℝ → ℝ → ℝ} {U : Set Space}
  {ι : ℝ} {B : Space → Space}


def Tracks (k : Collar B) (T : Set Space) : Prop :=
  ∀ x ∈ closure k.Ω, ∃ y ∈ T, dist x y ≤ |k.h x|

variable {A : ℝ}

theorem strength {q g : Space} (p : ‖g‖ < A*‖q‖) : q ≠ 0 := by
  intro z
  simp only [z,norm_zero,mul_zero] at p
  exact (norm_nonneg _).not_gt p

theorem offset_le {x : Space} {g : Space → Space}
    (p : ‖g x‖ < A * ‖B x‖) : ‖corrector B g x‖ ≤ A := by
  have a : 0 < ‖B x‖ := norm_pos_iff.mpr (strength p)
  rw [corrector,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
  exact le_trans (norm_cross_le _ _) (by nlinarith only [mul_lt_mul_of_pos_right p a])

/-- The field threshold is required only on the marked torus.
The same collar controls both Euclidean distance and volume estimates. -/
theorem tracking_collar (e : EmbeddedTorus R Z) (a : AnalyticOnNhd ℝ (Forms.torusMap R Z) univ)
    (w : Irrational ι) (f : FieldTorus B R Z ι) (u : IsOpen U)
    (m : ContDiffOn ℝ 1 B U) (s : range (Forms.torusMap R Z) ⊆ U)
    (pa : 0 < A) (hB : ∀ x ∈ range (Forms.torusMap R Z), 1 < A * ‖B x‖) :
    ∃ k : Collar B, Follows k U (range (Forms.torusMap R Z)) ∧ k.A = A ∧
      Tracks k (range (Forms.torusMap R Z)) := by
  obtain ⟨h,c,z,t,o⟩ := unit_defining e a w
  let K := Forms.torusMap R Z
  let V := (U ∩ interior {x | ‖gradient h x‖ < A * ‖B x‖}) ∩ near_level K h
  have j : IsOpen V := (u.inter isOpen_interior).inter isOpen_interior
  have b : V ⊆ U := fun _ t => t.1.1
  have g : ∀ x ∈ V, ‖gradient h x‖ < A * ‖B x‖ := fun _ t => interior_subset t.1.2
  have n : ∀ x ∈ V, B x ≠ 0 := fun _ t => strength (g _ t)
  have i : range K ⊆ V := by
    intro x p
    refine ⟨⟨s p,mem_interior_iff_mem_nhds.mpr ?_⟩,o p⟩
    have t₁ := (gradient_test c).1.continuous.continuousAt.norm (a:=x)
    have t₂ := (m.continuousOn.continuousAt (u.mem_nhds (s p))).norm.const_mul A
    apply (t₁.eventually_lt t₂)
    rw [show ‖gradient h x‖ = 1 by obtain ⟨q,rfl⟩ := p; exact t q]
    exact hB x p
  obtain ⟨δ,p,r⟩ := e.periodicTorus.isCompact_range_torusMap.exists_cthickening_subset_open j i

  let D := thickening δ (range K)
  have k : closure D ⊆ V :=
    (closure_minimal (thickening_subset_cthickening ..) isClosed_cthickening).trans r
  have d : IsCompact (closure D) :=
    (e.periodicTorus.isCompact_range_torusMap.cthickening (r:=δ)).of_isClosed_subset
      isClosed_closure (closure_minimal (thickening_subset_cthickening ..) isClosed_cthickening)
  have on : range K ⊆ D := self_subset_thickening p _
  have v : closure D ⊆ near_level K h := fun _ j => (k j).2
  obtain ⟨_,_,C,pc,dy⟩ := corrector_bounds d j k (m.mono b) n c
  obtain ⟨G,pg,tg⟩ := tangential_bound d j k (m.mono b) n c (on.trans subset_closure)
    v (magnetic_normal e f c z)
  let q : Collar B := ⟨D,h,gradient h,δ,A,C,G,p,pa.le,pc,pg,isOpen_thickening,
    c.continuous.continuousOn,at_edge v,m.continuousOn.mono (subset_closure.trans (k.trans b)),
    fun _ x => n _ (k (subset_closure x)),
    fun x _ => (c.differentiable (by norm_num) x).hasGradientAt.hasFDerivAt,
    fun _ x => (regular_corrector j (m.mono b) n c (k (subset_closure x))).differentiableAt one_ne_zero,
    fun _ x => offset_le (g _ (k (subset_closure x))),
    fun _ x => (dy _ (subset_closure x)).2,fun _ x => tg _ (subset_closure x)⟩
  refine ⟨q,⟨?_,d,k.trans b,level_strip e v⟩,rfl,fun _ l => interior_subset (v l)⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨on (mem_range_self x),z x⟩

end Resolved.Orbit

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
