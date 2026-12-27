/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularThermalExit
public import PlasmaLean.Design.CircularFiniteLaunch
public import PlasmaLean.Design.CircularPositiveLaunch

/-! # Simultaneous spatial and velocity truncation of Maxwellian launches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Liouville

open Set MeasureTheory Lorentz Fields Filter Topology

/-- One compact subset of an open phase region suffices simultaneously
for a finite family of finite, nonzero launch weights. -/
private theorem phase_cutoff {A : Set Phase} (op : IsOpen A)
    {ι : Type*} [Finite ι] (μ : ι → Measure Phase)
    (fin : ∀ i, μ i A ≠ ⊤) (pos : ∀ i, 0 < (μ i).real A) {δ : ℝ} (pd : 0 < δ) :
    ∃ K : Set Phase, IsCompact K ∧ K ⊆ A ∧
      ∀ i, (μ i).real (A \ K) < δ * (μ i).real A := by
  let _ := op.locallyCompactSpace
  let F := fun n => Subtype.val '' compactCovering A n
  have cp (n) : IsCompact (F n) :=
    (isCompact_compactCovering A n).image continuous_subtypeVal
  have empty : (⋂ n, A \ F n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have h := mem_iInter.mp hx
    obtain ⟨n,hn⟩ := exists_mem_compactCovering (⟨x,(h 0).1⟩ : A)
    exact (h n).2 ⟨_,hn,rfl⟩
  have good : ∀ᶠ n in atTop, ∀ i, (μ i).real (A \ F n) < δ * (μ i).real A := by
    rw [eventually_all]
    intro i
    have lim := tendsto_measure_iInter_atTop (μ := μ i) (s := fun n => A \ F n)
      (fun n => (op.measurableSet.diff (cp n).measurableSet).nullMeasurableSet)
      (fun _ _ h => sdiff_subset_sdiff_right (image_mono (compactCovering_subset A h)))
      ⟨0,ne_top_of_le_ne_top (fin i) (measure_mono sdiff_subset)⟩
    rw [empty,measure_empty] at lim
    have lr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim
    rw [ENNReal.toReal_zero] at lr
    exact lr.eventually (gt_mem_nhds (mul_pos pd (pos i)))
  obtain ⟨n,h⟩ := good.exists
  exact ⟨F n,cp n,by rintro _ ⟨x,_,rfl⟩; exact x.property,h⟩

/-- The spatial cutoff and physical speed limit are chosen before the
flight, simultaneously for Maxwellian particle and energy weighting. -/
theorem flight_cutoff {U : Set Space} (op : IsOpen U) (bd : Bornology.IsBounded U)
    (ne : U.Nonempty) {β δ : ℝ} (pb : 0 < β) (pd : 0 < δ) :
    ∃ S : Set Space, IsCompact S ∧ S ⊆ U ∧ ∃ V : ℝ, 0 < V ∧ ∀ en : Bool,
      let μ := ensemble (weight β en)
      let A := position ⁻¹' ((WithLp.toLp 2) ⁻¹' U)
      μ A ≠ ⊤ ∧ 0 < μ.real A ∧
      μ.real (A ∩ {x | WithLp.toLp 2 (position x) ∉ S ∨ V < ‖(WithLp.toLp 2 (velocity x) : Space)‖})
        < δ * μ.real A := by
  let e : Vec3 ≃L[ℝ] Space := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  let A := position ⁻¹' (e ⁻¹' U)
  have cx : Continuous position := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i <;> exact continuous_apply _
  have cv : Continuous velocity := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i <;> exact continuous_apply _
  have ou := op.preimage e.continuous
  have fu : volume (e ⁻¹' U) ≠ ⊤ :=
    ne_top_of_le_ne_top (e.toHomeomorph.isCompact_preimage.mpr bd.isCompact_closure).measure_lt_top.ne
      (measure_mono (preimage_mono subset_closure))
  let μ := fun en => ensemble (weight β en)
  have fin (en) : μ en A ≠ ⊤ := finite_launch pb en ou.measurableSet fu
  have pos (en) : 0 < (μ en).real A := ENNReal.toReal_pos
    (positive_launch ou (ne.preimage e.surjective) β en) (fin en)
  obtain ⟨K,cp,sub,h⟩ := phase_cutoff (ou.preimage cx) μ fin pos pd
  obtain ⟨C,hC⟩ := cp.exists_bound_of_continuousOn (e.continuous.comp cv).continuousOn
  refine ⟨(e ∘ position) '' K,cp.image (e.continuous.comp cx),image_subset_iff.mpr sub,
    max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro en
  refine ⟨fin en,pos en,lt_of_le_of_lt (measureReal_mono ?_
    (ne_top_of_le_ne_top (fin en) (measure_mono sdiff_subset))) (h en)⟩
  rintro x ⟨hx,bad⟩
  refine ⟨hx,fun m => ?_⟩
  exact bad.elim (fun out => out (mem_image_of_mem _ m))
    (fun gt => gt.not_ge ((hC x m).trans (le_max_right _ _)))

end PlasmaLean.Circular.Liouville
