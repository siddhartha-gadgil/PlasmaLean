/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceSpeed

/-! # Renormalizing mild L¹ solutions along characteristics -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace Spatial
open Average (V)
variable {φ ψ a : Base → ℝ} {b : Base → Grad} {x : Space} {T : ℝ}
  {w : Fin 6 → Space → ℝ} {m q : Fin 6 → ℝ} {D H : Flight.Field}
  {Y Z : ℝ → Total} {U G : Base → ℝ} {F : Base → Space}

theorem Project.replace {t : ℝ} (r : Project m q D H w Y Z U F G t x)
    (pos : 0 ≤ U (x,t)) :
    Project m q D H w Y Z (fun z => max 0 (U z)) F G t x :=
  ⟨r.mass_int,r.flux_int,r.cost_int,(max_eq_right pos).trans r.value,r.flux,r.cost⟩

theorem Localized.inputs (r : Localized m q D H Y Z T w) (pm : ∀ i, 0 < m i)
    (pw : ∀ i p, 0 ≤ w i p)
    (py : ∀ t ∈ Icc 0 T, ∀ᵐ z ∂ν, 0 ≤ Y t z)
    {v : ℝ} (s : ∀ z, Spatial.mass w z ≠ 0 → ‖speed m z‖ ≤ v) :
    ∃ (U : Base → ℝ) (F : Base → Space) (G : Base → ℝ),
      Measurable F ∧ Measurable G ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ y, Project m q D H w Y Z U F G t y) ∧
      ∀ x, Lateral.Inputs x T v U F (fun y => density w (slice (Y 0) y)) G := by
  obtain ⟨U,F,G,mu,mf,mg,iu,iv,ig,g⟩ := r.exists_project pm
  let V := fun z => max 0 (U z)
  have u : Measurable V := measurable_const.max mu
  have l : Integrable V := iu.norm.mono' u.aestronglyMeasurable (ae_of_all _ fun z =>
    (Real.norm_of_nonneg (le_max_left 0 (U z))).le.trans (max_le
      (norm_nonneg _) (le_abs_self _)))
  have j : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ y,
      Project m q D H w Y Z V F G t y ∧ ‖F (y,t)‖ ≤ v * V (y,t) := by
    filter_upwards [g,ae_restrict_mem measurableSet_Ioc] with t gt ht
    filter_upwards [gt,Measure.ae_ae_of_ae_prod (py t (Ioc_subset_Icc_self ht))] with y gy hy
    obtain ⟨a,b⟩ := gy.speed_bound pw hy s
    exact ⟨gy.replace a,by unfold V; rw [max_eq_right a]; exact b⟩
  have a := j.mono fun _ ht => ht.mono fun _ hy => hy.1
  refine ⟨V,F,G,mf,mg,a,fun x => ?_⟩
  have m : Lateral.cylinder x T ≤ volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  exact ⟨r.law pm a (l.mono_measure m) (iv.mono_measure m) (ig.mono_measure m),
    (density_int r.smooth r.supp _).integrableOn,ig.mono_measure m,u,l.mono_measure m,
    fun _ => le_max_left _ _,roll_ae (measurableSet_le mf.norm (measurable_const.mul u))
      (j.mono fun _ ht => ht.mono fun _ hy => hy.2)⟩

end Spatial

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
