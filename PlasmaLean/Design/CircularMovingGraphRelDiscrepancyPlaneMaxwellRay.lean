/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarFieldEnergy
public import PlasmaLean.Design.CircularMovingGraphPlanarKineticLaw

/-! # The two-face scalar Maxwell balance -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Planar.Line
open scoped RealInnerProductSpace

variable {T D : ℝ} {φ a b : ℝ → ℝ → ℝ}
    {W : ℝ → Space} {J : ℝ × ℝ → Space}

/-- Endpoint values are retained. Absolute continuity is required only
along the rays, so the free component may be a bounded measurable step. -/
theorem ray {j : ℝ → ℝ} (i : IntervalIntegrable j volume 0 T)
    (h : Partials φ a b) (σ x u : ℝ) :
    let Y := fun t => u - ∫ s in (0:ℝ)..t, j s
    (∫ t in (0:ℝ)..T, Y t * (a t (x+σ*t) + σ*b t (x+σ*t)) -
      j t * φ t (x+σ*t)) = Y T * φ T (x+σ*T) - u * φ 0 x := by
  intro Y
  have c : AbsolutelyContinuousOnInterval (fun _ => u) 0 T :=
    ContDiffOn.absolutelyContinuousOnInterval contDiffOn_const
  have cy : AbsolutelyContinuousOnInterval Y 0 T :=
    c.sub (i.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have z := cy.fun_mul (h.path_ac σ x T)
  have v : Y 0 * φ 0 (x+σ*0) = u * φ 0 x := by simp [Y]
  rw [← v]
  apply z.integral_eq_sub_of_ae_hasDerivAt
  filter_upwards [i.ae_hasDerivAt_integral] with t ht r
  have y : HasDerivAt Y (-j t) t :=
    (ht (uIoc_subset_uIcc r) _ left_mem_uIcc).const_sub u
  convert y.mul (h.path σ x t) using 1
  ring

theorem trace_int (p : 0 ≤ T) (h : Partials φ a b) (k : Window T φ) :
    Integrable (φ T) := by
  obtain ⟨R,d⟩ := k
  have e : Continuous (φ T) := h.cont.comp (continuous_const.prodMk continuous_id)
  apply e.integrable_of_hasCompactSupport
  exact HasCompactSupport.intro (isCompact_closedBall 0 R)
    (fun x h => d T ⟨p,le_rfl⟩ x (by simpa [mem_closedBall] using h))

def pulse (σ : ℝ) (I : ℝ → ℝ) (j : ℝ × ℝ → ℝ) (φ a b : ℝ → ℝ → ℝ)
    (z : ℝ × ℝ) :=
  mode σ I j z * (a z.1 z.2 + σ*b z.1 z.2) - j z * φ z.1 z.2

theorem two_faces {I : ℝ → ℝ} {j : ℝ × ℝ → ℝ}
    (σ : ℝ) (p : 0 ≤ T) (i : Bounded I) (l : Bounded j)
    (h : Partials φ a b) (k : Window T φ) :
    Balance T (pulse σ I j φ a b) (fun x =>
      mode σ I j (T,x)*φ T x - I x*φ 0 x) := by
  obtain ⟨C,_,c⟩ := mode_bound σ i l T
  obtain ⟨M,d⟩ := i.2
  obtain ⟨B,g⟩ := l.2
  have m := mode_meas σ i.1 l.1
  obtain ⟨u,v⟩ := h.integrable k
  have y : Integrable (pulse σ I j φ a b) (Planar.slab T) := by
    refine ((u.add (v.const_mul σ)).bdd_mul m.aestronglyMeasurable (c := C) ?_).sub
      ((k.integrable h.cont).bdd_mul l.1.aestronglyMeasurable (c := B)
        (ae_of_all _ g))
    filter_upwards [slab_interior T] with z hz
    exact c _ (Ioo_subset_Icc_self hz) _
  let U := fun x => mode σ I j (T,x)*φ T x
  have it : Integrable U :=
    (trace_int p h k).bdd_mul
      (m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (c := C) (ae_of_all _ (c _ ⟨p,le_rfl⟩))
  have ix : Integrable (fun x => I x*φ 0 x) :=
    (k.initial p h.cont).bdd_mul i.1.aestronglyMeasurable (c := M) (ae_of_all _ d)
  have iu : Integrable (fun x => U (x+σ*T)) :=
    (measurePreserving_add_right volume (σ*T)).integrable_comp_of_integrable it
  refine ⟨y,it.sub ix,?_⟩
  rw [by_rays y σ,integral_sub it ix,← integral_add_right_eq_self U (σ*T),
    ← integral_sub iu ix]
  apply integral_congr_ae
  filter_upwards with x
  change _ = mode σ I j (T,x+σ*T)*φ T (x+σ*T) - I x*φ 0 x
  rw [mode_on σ x I j p,← ray (l.interval σ x T) h σ x (I x),intervalIntegral.integral_of_le p]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [pulse,mode_on σ x I j ht.1.le]


end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
