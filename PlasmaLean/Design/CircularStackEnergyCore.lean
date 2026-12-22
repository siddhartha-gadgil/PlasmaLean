/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackEnergy

/-! # Vanishing of the matched harmonic extension by truncated energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow



namespace SmoothBoundary

open Construction.Flow.PhaseData Fields.QSRank Vacuum
open scoped RealInnerProductSpace Classical

/-- A matched flux with nonnegative divergence on each respective region
has zero divergence in the closed core. -/
theorem div_zero {R z : ℝ → ℝ → ℝ} (emb : EmbeddedTorus R z)
    (op : IsOpen (core R z)) (cp : IsCompact (closure (core R z)))
    {A B : Space → Space} (ca : ContDiff ℝ 1 A) (cb : ContDiff ℝ 1 B)
    (ka : HasCompactSupport A) (kb : HasCompactSupport B)
    (tan : ∀ x, ∃ v, fderiv ℝ (torusMap R z) x v = A (torusMap R z x) - B (torusMap R z x))
    (ai : ∀ x ∈ core R z, 0 ≤ fieldDiv A x)
    (bo : ∀ x ∉ core R z, 0 ≤ fieldDiv B x) :
    ∀ x ∈ closure (core R z), fieldDiv A x = 0 := by
  have ia := integrable_fieldDiv ca ka.isCompact (fun _ h => image_eq_zero_of_notMem_tsupport h)
  have ib := integrable_fieldDiv cb kb.isCompact (fun _ h => image_eq_zero_of_notMem_tsupport h)
  have h := Stress.core_div emb op cp (W := A-B) (ca.sub cb) (ka.sub kb) tan
  have e (x) : fieldDiv (A-B) x = fieldDiv A x - fieldDiv B x := by
    rw [fieldDiv,fieldDiv,fieldDiv,fderiv_sub (ca.differentiable one_ne_zero x)
      (cb.differentiable one_ne_zero x),divOp_sub]
  simp_rw [e] at h
  rw [integral_sub ia.integrableOn ib.integrableOn] at h
  have k := integral_add_compl op.measurableSet ib
  rw [integral_fieldDiv_eq_zero cb kb] at k
  have n : 0 ≤ ∫ x in (core R z)ᶜ, fieldDiv B x :=
    setIntegral_nonneg op.measurableSet.compl bo
  have eq : (∫ x in core R z, fieldDiv A x) = 0 :=
    le_antisymm (by linarith) (setIntegral_nonneg op.measurableSet ai)
  have ae := (integral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_mem op.measurableSet).mono ai) ia.integrableOn).mp eq
  have c := continuous_fieldDiv ca
  have same : EqOn (fieldDiv A) (fun _ => 0) (core R z) :=
    Measure.eqOn_of_ae_eq ae c.continuousOn continuousOn_const
      (by rw [op.interior_eq]; exact subset_closure)
  exact fun _ hx => same.closure c continuous_const hx

/-- Vanishing at every positive truncation level suffices, including at
points of the zero level, where the weighted identity is degenerate. -/
theorem gradient_zero {D : Set Space} (op : IsOpen D)
    {u : Space → ℝ} {Y : Space → Space} (cy : Continuous Y)
    (grad : ∀ x ∈ D, ∀ v, fderiv ℝ u x v = inner ℝ (Y x) v)
    (eq : ∀ ε : ℝ, 0 < ε → ∀ x ∈ D, max (|u x|-ε) 0 * ‖Y x‖^2 = 0) :
    ∀ x ∈ closure D, Y x = 0 := by
  have z : EqOn Y (fun _ => 0) D := by
    intro x hx
    by_contra ne
    change Y x ≠ 0 at ne
    have e : u =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [op.mem_nhds hx,cy.continuousAt.eventually_ne ne] with y hy ny
      by_contra hy'
      have py := abs_pos.mpr (show u y ≠ 0 from hy')
      have p : 0 < max (|u y|-|u y|/2) 0 :=
        lt_of_lt_of_le (sub_pos.mpr (half_lt_self py)) (le_max_left _ _)
      exact (mul_pos p (pow_pos (norm_pos_iff.mpr ny) 2)).ne' (eq _ (half_pos py) y hy)
    have h := grad x hx (Y x)
    rw [e.fderiv_eq,fderiv_const_apply,real_inner_self_eq_norm_sq] at h
    exact (pow_pos (norm_pos_iff.mpr ne) 2).ne h
  exact fun _ hx => z.closure cy continuous_const hx

end SmoothBoundary

end PlasmaLean.Circular.CoilControl
