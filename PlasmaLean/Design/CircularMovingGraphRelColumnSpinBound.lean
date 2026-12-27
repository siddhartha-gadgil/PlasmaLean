/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnEnergyTransferTime
public import PlasmaLean.Design.CircularMovingGraphRelColumnEnergyFinal

/-! # Angular derivative bounds on compact annuli -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change
open Energy Translate Change.Harmonic

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {K : Set Y} {h R α a b : ℝ} {χ : Y → ℝ}

private theorem floor_min (k : IsCompact K) {f : Y → ℝ} (c : ContinuousOn f K)
    (p : ∀ x ∈ K, 0 < f x) : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, δ ≤ f x := by
  rcases K.eq_empty_or_nonempty with rfl|m
  · exact ⟨1,one_pos,by simp⟩
  obtain ⟨x,hx,a⟩ := k.exists_isMinOn m c
  exact ⟨_,p x hx,fun _ hy => a hy⟩

theorem spin_integrable (k : IsCompact K) (i : Fin 6) (j : Fin 3)
    (pa : 0 < a) (pb : 0 < b) :
    Integrable (fun z : ℝ × Y => rotation j (averaged r i a b z.1) z.2 ^ 2)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict K)) := by
  have q : Confined T (fun t => rotation j (averaged r i a b t)) :=
    (confined_phase r i).first (rectangle_smooth _ _) (rectangle_compact pa pb)
      (species_local r i) (Confined.spatial (tangent_smooth j).continuous)
  obtain ⟨A,ca,m⟩ := (q.pow 2).range K k
  obtain ⟨B,bh⟩ := ca.exists_bound_of_continuousOn continuousOn_id
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact k.measure_lt_top⟩
  refine Integrable.of_bound (q.pow 2).meas.aestronglyMeasurable B ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod k.measurableSet)] with z hz
  exact bh _ (m _ (Ioc_subset_Icc_self hz.1) _ hz.2)

private theorem spin_compare (k : IsCompact K) (c : Annulus h R χ)
    (i : Fin 6) (j : Fin 3) (pa : 0 < a) (pb : 0 < b) (p : 0 < α)
    {δ : ℝ} (l : ∀ x ∈ K, δ ≤ Change.Harmonic.weight χ (fun z => z⁻¹) x * (α/‖x.2‖^3)) :
    δ * (∫ t in Ioc 0 T, ∫ x in K, rotation j (averaged r i a b t) x ^ 2) ≤
      ∫ t in Ioc 0 T, rateIntegral r i α a b (Change.Harmonic.weight χ (fun z => z⁻¹)) t := by
  let W := Change.Harmonic.weight χ (fun z => z⁻¹)
  have g : Continuous (fun y => W y * (α / ‖y.2‖^3)) := by
    have eq : (fun y => W y * (α / ‖y.2‖^3)) = fun y => W y * softRate α h y.2 := by
      funext y
      rcases lt_or_ge ‖y.2‖ h with m|m
      · simp [W,Change.Harmonic.weight,c.off y m]
      rw [softRate_eq α c.pos m]
    rw [eq]
    exact (Change.Harmonic.weight_smooth c floor_profile.smooth).continuous.mul
      ((softRate_smooth _ _).continuous.comp continuous_snd)
  have d₁ : Confined T (fun t => dissipation α W (averaged r i a b t)) :=
    (Confined.spatial g).mul (rotation_sum_confined r i pa pb)
  have dj := d₁.joint c.compact.isCompact (by
    intro t _ x hx
    simp [dissipation,W,Change.Harmonic.weight,image_eq_zero_of_notMem_tsupport hx])
  have sj := spin_integrable r k i j pa pb
  rw [← integral_const_mul]
  apply integral_mono_ae (sj.integral_prod_left.const_mul _) dj.integral_prod_left
  filter_upwards [dj.prod_right_ae,sj.prod_right_ae] with t dt st
  rw [← integral_const_mul]
  refine (integral_mono_ae (st.const_mul δ) dt.integrableOn ?_).trans
    (setIntegral_le_integral dt (ae_of_all _ fun x => ?_))
  · filter_upwards [ae_restrict_mem k.measurableSet] with x hx
    exact mul_le_mul (l x hx) (Finset.single_le_sum (fun j _ =>
      sq_nonneg (rotation j (averaged r i a b t) x)) (Finset.mem_univ j)) (sq_nonneg _)
      (mul_nonneg (weight_pos c floor_profile x) (by positivity))
  exact mul_nonneg (mul_nonneg (weight_pos c floor_profile x) (by positivity))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- A common choice of scales controls every angular derivative for
every scattering species on the specified compact annulus. -/
theorem spin_bound (rate : Fin 6 → ℝ) (p : ∀ i, 0 ≤ rate i)
    (law : ∀ i s, 0 < s → angle i s = rate i/s^3)
    (k : IsCompact K) (away : ∀ x ∈ K, x.2 ≠ 0) :
    ∃ b : ScalePath, ∀ i, 0 < rate i → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ j : Fin 3,
      Integrable (fun z : ℝ × Y =>
        rotation j (averaged r i (b.a n*b.δ n) (b.δ n) z.1) z.2 ^ 2)
        ((volume.restrict (Ioc 0 T)).prod (volume.restrict K)) ∧
      (∫ t in Ioc 0 T, ∫ x in K,
        rotation j (averaged r i (b.a n*b.δ n) (b.δ n) t) x ^ 2) ≤ C := by
  obtain ⟨Z₀,z⟩ := k.exists_bound_of_continuousOn continuous_fst.continuousOn
  obtain ⟨R₀,rp⟩ := k.exists_bound_of_continuousOn continuous_snd.continuousOn
  obtain ⟨d₀,pd,lo⟩ := floor_min k continuous_snd.norm.continuousOn
    (fun x hx => norm_pos_iff.mpr (away x hx))
  obtain ⟨C,pc,w⟩ := Energy.uniform r rate p law (le_max_left 1 R₀)
  obtain ⟨h,χ,b,c,_,plateau,_,_,_,bound⟩ := w 1 one_pos le_rfl Z₀ d₀ pd
  refine ⟨b,?_⟩
  intro i pi
  let F := fun x : Y => Change.Harmonic.weight χ (fun z => z⁻¹) x * (rate i/‖x.2‖^3)
  have cf : ContinuousOn F K :=
    (Change.Harmonic.weight_smooth c floor_profile.smooth).continuous.continuousOn.mul
      (continuousOn_const.div (continuous_snd.norm.pow 3).continuousOn
        fun x hx => pow_ne_zero _ (norm_ne_zero_iff.mpr (away x hx)))
  have pf (x) (hx : x ∈ K) : 0 < F x := by
    have nz := norm_pos_iff.mpr (away x hx)
    have m := beta_pos x.1
    unfold F Change.Harmonic.weight
    rw [plateau x (z x hx) (lo x hx) ((rp x hx).trans (le_max_right _ _))]
    positivity
  obtain ⟨δ,pδ,q⟩ := floor_min k cf pf
  refine ⟨C/δ,by positivity,?_⟩
  unfold within at bound
  filter_upwards [bound] with n hn
  intro j
  have pa := mul_pos (b.window n).1 (b.positive n)
  refine ⟨spin_integrable r k i j pa (b.positive n),?_⟩
  rw [le_div_iff₀ pδ,mul_comm]
  simpa only [div_one,log_one,add_zero,mul_one] using
    (spin_compare r k c i j pa (b.positive n) pi q).trans (hn i)

end Change
end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
