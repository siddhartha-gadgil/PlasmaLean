/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceExist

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

theorem speed_margin (pm : ∀ i, 0 < m i)
    (k : ∀ i, HasCompactSupport (w i)) :
    ∃ v : ℝ, v ∈ Ico 0 1 ∧ ∀ z, mass w z ≠ 0 → ‖speed m z‖ ≤ v := by
  let K := ⋃ i, (fun y : Space => (i,y)) '' tsupport (w i)
  have cp : IsCompact K := isCompact_iUnion fun i =>
    (k i).isCompact.image (continuous_const.prodMk continuous_id)
  by_cases h : K.Nonempty
  · obtain ⟨z,_,b⟩ := cp.exists_isMaxOn h (speed_bounded pm).1.norm.continuousOn
    exact ⟨‖speed m z‖,⟨norm_nonneg _,Retarded.sublight (pm z.1) _⟩,
      fun y hy => b (mem_iUnion.mpr ⟨y.1,y.2,subset_tsupport _ hy,rfl⟩)⟩
  exact ⟨0,⟨le_rfl,zero_lt_one⟩,fun y hy => (h ⟨y,mem_iUnion.mpr
    ⟨y.1,y.2,subset_tsupport _ hy,rfl⟩⟩).elim⟩

theorem density_int (c : ∀ i, ContDiff ℝ 1 (w i))
    (k : ∀ i, HasCompactSupport (w i)) (y : Total) :
    Integrable (fun x => density w (slice y x)) := by
  obtain ⟨cw,C,b⟩ := weight_bounded c k
  have i : Integrable (fun z : Phase => y z * mass w z.2) ν :=
    (L1.integrable_coeFn y).mul_bdd (cw.comp continuous_snd).aestronglyMeasurable
      (ae_of_all _ fun z => b z.2)
  exact i.integral_prod_left

theorem Project.speed_bound {t v : ℝ} (r : Project m q D H w Y Z U F G t x)
    (pw : ∀ i p, 0 ≤ w i p)
    (py : ∀ᵐ p ∂Species.μ, 0 ≤ slice (Y t) x p)
    (s : ∀ z, mass w z ≠ 0 → ‖speed m z‖ ≤ v) :
    0 ≤ U (x,t) ∧ ‖F (x,t)‖ ≤ v * U (x,t) := by
  rw [r.value,r.flux,density,← integral_const_mul]
  refine ⟨integral_nonneg_of_ae (py.mono fun z hz => mul_nonneg hz (pw _ _)),?_⟩
  apply norm_integral_le_of_norm_le (r.mass_int.const_mul _)
  filter_upwards [py] with z hz
  change ‖(slice (Y t) x z * mass w z) • speed m z‖ ≤ _
  by_cases h : mass w z = 0
  · simp [h]
  rw [norm_smul,Real.norm_of_nonneg (mul_nonneg hz (show 0 ≤ mass w z from pw _ _)),mul_comm]
  exact mul_le_mul_of_nonneg_right (s z h) (mul_nonneg hz (pw _ _))

theorem roll_ae {P : Base → Prop} (me : MeasurableSet {y | P y})
    (g : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x, P (x,t)) :
    ∀ᵐ y ∂Lateral.cylinder x T, P y := by
  have a : ∀ᵐ u ∂(volume.restrict (Ioc (0:ℝ) T)).prod (volume : Measure Space), P u.swap :=
    (Measure.ae_prod_iff_ae_ae (me.preimage measurable_swap)).mpr g
  have b : ∀ᵐ y ∂(volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) T)), P y :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae a
  exact (ae_mono (Measure.prod_mono Measure.restrict_le_self le_rfl)) b

end Spatial

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
