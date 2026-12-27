/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellGroupDivergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # The Fourier Maxwell evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

variable {t : ℝ} {g : ℝ → State}

theorem primitive_ac {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (h : IntervalIntegrable f volume 0 t) (u : E) :
    AbsolutelyContinuousOnInterval (fun s => u + ∫ r in (0:ℝ)..s, f r) 0 t := by
  have a := h.norm.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc)
  rw [absolutelyContinuousOnInterval_iff] at a ⊢
  intro ε p
  obtain ⟨δ,q,d⟩ := a ε p
  refine ⟨δ,q,fun I hI l => lt_of_le_of_lt (Finset.sum_le_sum fun i hi => ?_) (d I hI l)⟩
  obtain ⟨b,c⟩ := hI.1 i hi
  have aux {x} (hx : x ∈ uIcc 0 t) : IntervalIntegrable f volume 0 x :=
    h.mono_set' (by grind [uIcc,uIoc])
  rw [dist_add_left,dist_eq_norm,Real.dist_eq,
    intervalIntegral.integral_interval_sub_left (aux b) (aux c),
    intervalIntegral.integral_interval_sub_left (aux b).norm (aux c).norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

theorem energy_int (u : State) (c : IntervalIntegrable g volume 0 t) :
    ‖forced u g t‖ ^ 2 - ‖u‖ ^ 2 =
      ∫ s in (0:ℝ)..t, 2 * (inner ℂ (forced u g s) (g s)).re := by
  let _ := InnerProductSpace.rclikeToReal ℂ State
  have h : AbsolutelyContinuousOnInterval (interaction u g) 0 t := primitive_ac (back_int c) u
  have n := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval h
  have a : AbsolutelyContinuousOnInterval (fun r => ‖interaction u g r‖^2) 0 t := by
    simp only [sq]
    exact n.mul n
  simp only [forced,LinearIsometry.norm_map,pairing]
  have z : interaction u g 0 = u := by simp [interaction]
  have w := a.integral_deriv_eq_sub
  rw [z] at w
  rw [← w]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(back_int c).ae_hasDerivAt_integral] with s hs mem
  rw [← RCLike.re_to_complex,← real_inner_eq_re_inner]
  exact ((hs (uIoc_subset_uIcc mem) 0 left_mem_uIcc).const_add u).norm_sq.deriv

theorem source_int (h : LocallyIntegrable g volume) (r : ℝ) :
    IntervalIntegrable g volume 0 r :=
  intervalIntegrable_iff.mpr ((h.integrableOn_isCompact isCompact_uIcc).mono_set
    uIoc_subset_uIcc)

theorem forced_local_cont (u : State) (h : LocallyIntegrable g volume) :
    Continuous (forced u g) := by
  have a (x y : ℝ) : IntervalIntegrable (fun s => free (-s) (g s)) volume x y :=
    (back_int (source_int h x)).symm.trans (back_int (source_int h y))
  exact free_joint.comp₂ continuous_id
    (continuous_const.add (intervalIntegral.continuous_primitive a 0))

theorem weak_int (u : State) (c : IntervalIntegrable g volume 0 t) :
    ∀ᵐ r : ℝ, r ∈ uIcc 0 t → ∀ v w : State, Graph v w →
      HasDerivAt (fun s => inner ℂ (forced u g s) v)
        (inner ℂ (g r) v - inner ℂ (forced u g r) w) r := by
  filter_upwards [(back_int c).ae_hasDerivAt_integral] with r h hr v w e
  have d := (e.derivative (-r)).scomp r (hasDerivAt_id' r).neg
  simp only [one_smul,neg_smul] at d
  have a := ((h hr 0 left_mem_uIcc).const_add u).inner ℂ d
  unfold forced
  simp_rw [pairing]
  rw [Function.comp_apply,inner_neg_right,(free (-r)).inner_map_map,add_comm,
    ← sub_eq_add_neg] at a
  exact a

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
