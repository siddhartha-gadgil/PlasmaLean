/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphConePhase

/-! # Direct peak comparison for mollified planar gradients -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Cone
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff
theorem spherical_peak {T L C : ℝ} (a d h : Box) (e : ℕ → Box)
    (time : 0 ≤ T) (base : 1 ≤ L) (weight : (∫ x, beta x) ≤ L)
    (box : (∫ x, beta x)*d.bound ≤ L)
    (wa : a.Wedge T) (wd : d.Wedge T) (wh : h.Wedge T) (we : ∀ n, (e n).Wedge T)
    (pc : 0 ≤ C) (ordinary : WeakMass T d.mass (fun t => C*d.mass t + C*a.peak t))
    (singular : ∀ n, WeakMass T (e n).mass (fun t => C*(e n).mass t + C*scale n*a.peak t))
    (cut : ∀ n, ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ᵐ z : ℝ, ∀ᵐ x,
      h.val s z x ≤ L*(e n).val s z x + L*cutoff n)
    (field : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ z : ℝ, ∀ᵐ x,
      a.val t z x ≤ L * retarded (packet d a h t) t z x) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ z, ∀ᵐ x,
      a.val t z x = 0 ∧ d.val t z x = 0 ∧ h.val t z x = 0 ∧ ∀ n, (e n).val t z x = 0 := by
  let K := max L (exp (C*T)*C)
  have kl : L ≤ K := le_max_left _ _
  have kc : exp (C*T)*C ≤ K := le_max_right _ _
  have ib : IntegrableOn (fun _ => (1:ℝ)) (Icc 0 T) := integrable_const _
  have positive : ∀ᵐ _s ∂volume.restrict (Icc 0 T), (1:ℝ) ≤ 1 := ae_of_all _ fun _ => le_rfl
  have g := a.peak_integrable T
  have pg := ae_of_all (volume.restrict (Icc 0 T)) a.peak_nonneg
  have p : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ accum a.peak s := by
    have m := accum_mono g pg
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simpa [accum] using m (left_mem_Icc.mpr time) hs hs.1
  apply spherical a d h e time (base.trans kl) (weight.trans kl) (box.trans kl)
    wa wd wh we ib positive
  · filter_upwards [ordinary.growth time pc pc (d.mass_integrable wd) g
      (fun t => integral_nonneg (d.col_pos t)) pg,p] with s ds ps
    simp only [one_mul]
    exact ds.trans (mul_le_mul_of_nonneg_right kc ps)
  · intro n
    filter_upwards [(singular n).growth time pc (mul_nonneg pc (scale_pos n).le)
      ((e n).mass_integrable (we n)) g (fun t => integral_nonneg ((e n).col_pos t)) pg,p]
      with s ds ps
    simp only [one_mul]
    rw [← mul_assoc] at ds
    exact ds.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right kc (scale_pos n).le) ps)
  · intro n
    filter_upwards [cut n] with s c
    filter_upwards [c] with z cz
    filter_upwards [cz] with x cx
    exact cx.trans (add_le_add (mul_le_mul_of_nonneg_right kl ((e n).nonneg _ _ _))
      (mul_le_mul_of_nonneg_right kl (cutoff_pos n).le))
  filter_upwards [field] with t ft
  filter_upwards [ft] with z fz
  filter_upwards [fz] with x fx
  have pr := nonneg_of_mul_nonneg_right ((a.nonneg _ _ _).trans fx) (zero_lt_one.trans_le base)
  exact fx.trans (mul_le_mul_of_nonneg_right kl pr)


end PlasmaLean.Circular.Construction.Flow.Persist.Cone
