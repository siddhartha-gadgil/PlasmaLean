/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedStrip

/-! # Uniform strip bounds on retarded spheres -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup MaxwellGroup.Kirchhoff Metric Real
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

variable {n : Space} {d t : ℝ}

theorem strip_integral (hn : ‖n‖ = 1) (c : ℝ) (hd : 0 ≤ d) (ht : 0 < t)
    {f : Ray → ℝ} {C : ℝ} (pc : 0 ≤ C) (b : ∀ w, ‖f w‖ ≤ t*C)
    (off : ∀ w ∉ strip n c t d, f w = 0) :
    ‖∫ w, f w ∂sphereLaw‖ ≤ 4*π*d*C := by
  have m := strip_meas n c t d
  have i : IntegrableOn (fun _ => t*C) (strip n c t d) sphereLaw := integrableOn_const
  refine (norm_integral_le_of_norm_le (i.integrable_indicator m) (ae_of_all _ fun w => ?_)).trans ?_
  · by_cases h : w ∈ strip n c t d
    · rw [indicator_of_mem h]
      exact b w
    rw [indicator_of_notMem h,off _ h,norm_zero]
  rw [integral_indicator m,setIntegral_const,smul_eq_mul,← mul_assoc,mul_comm _ t]
  exact mul_le_mul_of_nonneg_right (sphere_strip hn c hd ht) pc

/-- Error supported in either wavefront band, with a single radial weight. -/
theorem front_bands (hn : ‖n‖ = 1) (c : ℝ) (hd : 0 ≤ d) (ht : 0 ≤ t)
    {F : ℝ → Ray → ℝ} {C : ℝ} (pc : 0 ≤ C)
    (b : ∀ s ∈ Ioo 0 t, ∀ w, ‖F s w‖ ≤ C)
    (off : ∀ s ∈ Ioo 0 t, ∀ w : Ray,
      d < |c+(t-s)*⟪(w:Space),n⟫ + s| → d < |c+(t-s)*⟪(w:Space),n⟫ - s| → F s w = 0) :
    ‖∫ s in Ioo 0 t, (t-s) * ∫ w, F s w ∂sphereLaw‖ ≤ t * (8*π*d*C) := by
  have i : IntegrableOn (fun _ => 8*π*d*C) (Ioo 0 t) := integrableOn_const measure_Ioo_lt_top.ne
  refine (norm_integral_le_of_norm_le i ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    let U := strip n (c+s) (t-s) d ∪ strip n (c-s) (t-s) d
    have m : MeasurableSet U := (strip_meas _ _ _ _).union (strip_meas _ _ _ _)
    have j : IntegrableOn (fun _ => C) U sphereLaw := integrableOn_const
    have a : 0 < t-s := sub_pos.mpr hs.2
    rw [norm_mul,Real.norm_of_nonneg a.le]
    refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le
      (j.integrable_indicator m) (ae_of_all _ fun w => ?_)) a.le).trans ?_
    · by_cases hw : w ∈ U
      · rw [indicator_of_mem hw]
        exact b _ hs w
      have q : d < |c+s+(t-s)*⟪(w:Space),n⟫| := lt_of_not_ge (fun y => hw (.inl y))
      have r : d < |c-s+(t-s)*⟪(w:Space),n⟫| := lt_of_not_ge (fun y => hw (.inr y))
      rw [indicator_of_notMem hw,off _ hs _ (by rwa [add_right_comm] at q)
        (by rwa [sub_add_eq_add_sub] at r),norm_zero]
    rw [integral_indicator m,setIntegral_const,smul_eq_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ pc
    refine (mul_le_mul_of_nonneg_left (measureReal_union_le _ _) a.le).trans ?_
    rw [mul_add]
    linarith [sphere_strip hn (c+s) hd a,sphere_strip hn (c-s) hd a]
  rw [setIntegral_const,smul_eq_mul,volume_real_Ioo,sub_zero,max_eq_left ht]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded
