/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphConePhaseWeak

/-! # Weighted phase inequalities and the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Cone
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

variable {T C M : ℝ} {u g : ℝ → ℝ}

/-- Gronwall with measurable time slices and an accumulated forcing term.
Only the forcing carries the scale M. -/
theorem WeakMass.growth (w : WeakMass T u (fun t => C*u t + M*g t))
    (pt : 0 ≤ T) (pc : 0 ≤ C) (pm : 0 ≤ M) (iu : IntegrableOn u (Icc 0 T))
    (ig : IntegrableOn g (Icc 0 T)) (pu : ∀ t, 0 ≤ u t)
    (pg : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ g s) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ≤ exp (C*T)*M*accum g t := by
  have i : IntegrableOn (fun t => C*u t + M*g t) (Icc 0 T) :=
    (iu.const_mul C).add (ig.const_mul M)
  have eq := w.bound pt iu i pu (pg.mono fun s p =>
    add_nonneg (mul_nonneg pc (pu _)) (mul_nonneg pm p))
  have m := accum_mono ig pg
  filter_upwards [ae_restrict_mem measurableSet_Icc,eq] with t ht et
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  have p : 0 ≤ accum g t := by simpa [accum] using m (left_mem_Icc.mpr pt) ht ht.1
  have b (s : ℝ) (hs : s ∈ Icc 0 t)
      (es : u s ≤ accum (fun t => C*u t + M*g t) s) :
      u s ≤ M*accum g t + ∫ x in (0:ℝ)..s, C*u x := by
    have ss := Icc_subset_Icc (le_refl (0:ℝ)) (hs.2.trans ht.2)
    unfold accum at es
    dsimp only at es
    rw [intervalIntegral.integral_add
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr ((iu.mono_set ss).const_mul C))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr ((ig.mono_set ss).const_mul M)),
      add_comm,intervalIntegral.integral_const_mul] at es
    exact es.trans (add_le_add_left (mul_le_mul_of_nonneg_left (m (sub hs) ht hs.2) pm) _)
  have h := TauCeti.le_mul_exp_integral_of_le_add_integral_mul (u := u)
    (show IntegrableOn (fun _ => C) (Icc 0 t) from integrableOn_const measure_Icc_lt_top.ne)
    (ae_of_all _ fun _ => pc) ((iu.mono_set sub).const_mul C)
    (((ae_restrict_mem measurableSet_Icc).and
      (ae_restrict_of_ae_restrict_of_subset sub eq)).mono fun s a => b s a.1 a.2)
    (right_mem_Icc.mpr ht.1) (b t (right_mem_Icc.mpr ht.1) et)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_comm t] at h
  rw [mul_assoc,mul_comm (exp _)]
  exact h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ht.2 pc)) (mul_nonneg pm p))

end PlasmaLean.Circular.Construction.Flow.Persist.Cone
