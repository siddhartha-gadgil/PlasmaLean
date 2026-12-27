/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphTransverse
public import PlasmaLean.Design.CircularMovingGraphPlanarEssential

/-! # Weighted phase inequalities and the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Cone
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

variable {T : ℝ} {u g ψ : ℝ → ℝ}

/-- Nonnegative time tests with prescribed negative derivatives and zero
terminal value. No time continuity of the mass is assumed. -/
def WeakMass (T : ℝ) (u g : ℝ → ℝ) : Prop :=
  ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ t, 0 ≤ ψ t) →
    (∫ t in Icc 0 T, ψ t * u t) ≤
      ∫ s in Icc 0 T, g s * (∫ t in s..T, ψ t)

theorem triangular (ig : IntegrableOn g (Icc 0 T)) (c : Continuous ψ) :
    (∫ s in Icc 0 T, g s * (∫ t in s..T, ψ t)) =
      ∫ t in Icc 0 T, ψ t * accum g t := by
  let μ := volume.restrict (Icc (0:ℝ) T)
  let f (s t : ℝ) := if s ≤ t then g s * ψ t else 0
  have i : Integrable (Function.uncurry f) (μ.prod μ) :=
    (Integrable.mul_prod ig (c.continuousOn.integrableOn_compact isCompact_Icc)).indicator
      (measurableSet_le measurable_fst measurable_snd)
  refine Eq.trans ?_ ((integral_integral_swap i).trans ?_)
  · apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    change _ = ∫ t, (Ici s).indicator (fun t => g s * ψ t) t ∂μ
    rw [integral_indicator measurableSet_Ici]
    unfold μ
    dsimp only
    rw [Measure.restrict_restrict measurableSet_Ici,show Ici s ∩ Icc 0 T = Icc s T by
      ext y; exact ⟨fun p => ⟨p.1,p.2.2⟩,fun p => ⟨p.1,hs.1.trans p.1,p.2⟩⟩,
      integral_const_mul,intervalIntegral.integral_of_le hs.2,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  change (∫ s, (Iic t).indicator (fun s => g s * ψ t) s ∂μ) = _
  rw [integral_indicator measurableSet_Iic]
  unfold μ accum
  dsimp only
  rw [Measure.restrict_restrict measurableSet_Iic,show Iic t ∩ Icc 0 T = Icc 0 t by
    ext y; exact ⟨fun p => ⟨p.2.1,p.1⟩,fun p => ⟨p.2,p.1,p.2.trans ht.2⟩⟩,
    integral_mul_const,mul_comm,intervalIntegral.integral_of_le ht.1,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

theorem WeakMass.bound (w : WeakMass T u g) (pt : 0 ≤ T)
    (iu : IntegrableOn u (Icc 0 T)) (ig : IntegrableOn g (Icc 0 T))
    (pu : ∀ t, 0 ≤ u t) (pg : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ g s) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ≤ accum g t := by
  let C := accum g T
  let R := (Icc 0 T).indicator (fun t => (u t - accum g t) + C)
  have m := accum_mono ig pg
  have p : 0 ≤ C := by
    simpa [C,accum] using m (left_mem_Icc.mpr pt) (right_mem_Icc.mpr pt) pt
  have i : IntegrableOn (accum g) (Icc 0 T) := (primitive pt ig).integrableOn_compact isCompact_Icc
  have j : Integrable R :=
    ((iu.sub i).add (integrableOn_const (C := C) measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  have pair (ψ : ℝ → ℝ) (c : ContDiff ℝ ∞ ψ) (k : HasCompactSupport ψ) (a : ∀ t, 0 ≤ ψ t) :
      |∫ t, ψ t * R t| ≤ C*(∫ t, ψ t) := by
    have e := w ψ c k a
    rw [triangular ig c.continuous] at e
    have l := c.continuous.integrable_of_hasCompactSupport k (μ := volume)
    have l' : IntegrableOn ψ (Icc 0 T) := l.integrableOn
    have s := iu.continuousOn_mul c.continuous.continuousOn isCompact_Icc
    have t := i.continuousOn_mul c.continuous.continuousOn isCompact_Icc
    unfold R
    simp_rw [← indicator_mul_right]
    rw [integral_indicator measurableSet_Icc,abs_of_nonneg (setIntegral_nonneg measurableSet_Icc
      (fun x hx => mul_nonneg (a x) (by
        have : accum g x ≤ C := m hx (right_mem_Icc.mpr pt) hx.2
        linarith [pu x])))]
    simp_rw [mul_add,mul_sub]
    have l'' : Integrable (fun x => ψ x * C) (volume.restrict (Icc 0 T)) := Integrable.mul_const l' C
    have z : Integrable (fun x => ψ x*u x - ψ x*accum g x) (volume.restrict (Icc 0 T)) := s.sub t
    rw [integral_add z l'',integral_sub s t,integral_mul_const,mul_comm C]
    exact (add_le_of_nonpos_left (sub_nonpos.mpr e)).trans
      (mul_le_mul_of_nonneg_right (setIntegral_le_integral l (ae_of_all _ a)) p)
  filter_upwards [ae_restrict_of_ae (Planar.ae_of_pair j.locallyIntegrable pair),
    ae_restrict_mem measurableSet_Icc] with t ht h
  rw [show R t = u t - accum g t + C from indicator_of_mem h _] at ht
  linarith [(abs_le.mp ht).2]

end PlasmaLean.Circular.Construction.Flow.Persist.Cone
