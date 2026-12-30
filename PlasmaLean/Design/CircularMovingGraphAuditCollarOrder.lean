/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditCollarSlice
public import PlasmaLean.Design.CircularMovingGraphAuditPsi

/-! # Fractional regularity of the compactly supported normal lift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology MeasureTheory Real Metric Fields
open CoilControl CoilControl.Newton Frequency CurvedFace
open scoped ContDiff FourierTransform SchwartzMap
namespace LiftAudit.Collar
/-- Chart definition of Sobolev order s+1/2 for a field supported in
one analytic collar and written in the smooth unit normal frame. The
coefficient is extended by zero on the entire infinite cylinder. -/
def HalfOrder (i : CurvedFace) (s : ℕ) (E : ScalarModes →ₗ[ℝ] (Space → Space)) :=
  ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ i.AnalyticBand d ∧
    ∀ x, (∀ y, y ∉ i.tube '' cellBand (d/2) → E x y = 0) ∧
    ∃ g : ℝ → Label, Continuous (Function.uncurry g) ∧
      (∀ r, SmoothBoundary.Periodic (g r)) ∧
      (∀ r, d/2 ≤ |r| → ∀ q, g r q = 0) ∧
      (∀ r, |r| ≤ d → ∀ q, E x (i.tube (r,q)) = g r q • i.N q) ∧
      Bound s (fun j t => loadCoeff (g t) j) (C * ‖x‖^2)

variable {i o : CurvedFace} {V W : Set Space} {d : ℝ}
    {F : ScalarModes →ₗ[ℝ] (Space → Space)}

theorem fractional {s : ℕ} (hs : 4 ≤ s) (h : i.Profile s d F) :
    HalfOrder i s (-F) := by
  obtain ⟨p,band,fix,b,c,k,_,support,g⟩ := h
  obtain ⟨C,pc,all⟩ := half_order hs c k
  refine ⟨d,C,p,pc,band,?_⟩
  intro x
  rw [LinearMap.neg_apply,← map_neg]
  refine ⟨fix (-x),fun r q => (damped s b (-x) r q).re,?_,
    damped_periodic _ _ _,
    fun r hr q => ?_,g (-x),?_⟩
  · have a := (damped_joint c k (s:=s) (m:=0) (by omega)).continuous
    exact (a.comp (continuous_const.prodMk continuous_id)).re
  · change (damped s b (-x) r q).re = 0
    rw [damped_vanish s (-x) (half_pos p) k support.subset hr,Complex.zero_re]
  simpa only [norm_neg] using all (-x)

theorem outward (h : i.Profile 19 d F) (sub : i.tube '' cellBand d ⊆ V)
    (c : ContDiff ℝ 15 (fun p : ScalarModes × Space => F p.1 p.2)) :
    ∃ a : Extension i V, a.E = -F ∧ HalfOrder i 19 a.E := by
  have norm := fractional (by decide) h
  obtain ⟨p,_,fix,b,_,_,z,_,g⟩ := h
  have cp := (compact_cellBand d).image (i.tube_analytic i.normal_analytic).continuous
  refine ⟨⟨-F,_,cp,sub,?_,c.neg,?_⟩,rfl,norm⟩
  · intro x y hy
    have u := i.tube_band_mono (half_le_self p.le)
    rw [LinearMap.neg_apply,Pi.neg_apply,fix _ _ (fun a => hy (u a)),neg_zero]
  intro x q
  have t := g x 0 (by simpa using p.le) q
  simp only [CurvedFace.tube,CurvedFace.ray,zero_smul,add_zero,damped_zero _ z,Complex.ofReal_re] at t
  rw [LinearMap.neg_apply,Pi.neg_apply,t,smul_neg]

theorem localize (p : 0 < d) (a : IsOpen V) (b : IsOpen W) (dis : Disjoint V W)
    (u : range i.toTestFace.map ⊆ V) (sub : i.tube '' cellBand d ⊆ V ∪ W) :
    i.tube '' cellBand d ⊆ V := by
  rintro _ ⟨⟨r,q⟩,⟨hr,hq⟩,rfl⟩
  let T := fun r => i.tube (r,q)
  have c : Continuous T :=
    (i.tube_analytic i.normal_analytic).continuous.comp (continuous_id.prodMk continuous_const)
  have t : IsPreconnected (T '' Icc (-d) d) :=
    isPreconnected_Icc.image T c.continuousOn
  refine t.subset_left_of_subset_union a b dis ?_ ?_ (mem_image_of_mem T hr)
  · rintro _ ⟨s,h,rfl⟩
    exact sub ⟨(s,q),⟨h,hq⟩,rfl⟩
  · refine ⟨T 0,mem_image_of_mem T ⟨neg_nonpos.mpr p.le,p.le⟩,?_⟩
    simpa only [T,CurvedFace.tube,CurvedFace.ray,zero_smul,add_zero] using u (mem_range_self q)

end LiftAudit.Collar

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
