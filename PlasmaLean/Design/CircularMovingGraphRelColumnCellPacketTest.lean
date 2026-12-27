/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import PlasmaLean.Design.CircularMovingGraphRelColumnCellPacket

/-! # From compactly supported tests to actual radial probability densities -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species
open scoped NNReal ENNReal
open Rel.Kernel Rel.Kernel.Local

namespace Column

variable {μ : Measure Space} {f : Space → ℝ}

theorem packet_nonneg (c : Continuous f) (k : HasCompactSupport f)
    (test : ∀ g : Space → ℝ, Continuous g → HasCompactSupport g →
      (∫ x, f x * g x) = ∫ x, g x ∂μ) (x : Space) : 0 ≤ f x := by
  let g (y : Space) := max (-f y) 0
  have h : Continuous g := c.neg.max continuous_const
  have z : HasCompactSupport g := k.neg.sup HasCompactSupport.zero
  have nn (y : Space) : 0 ≤ -(f y*g y) := by
    rcases le_total 0 (f y) with a | a
    · simp [g,max_eq_right (neg_nonpos.mpr a)]
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg a (le_max_right _ _))
  by_contra! d
  have m : Continuous (fun y => -(f y*g y)) := (c.mul h).neg
  have v : -(f x*g x) ≠ 0 := neg_ne_zero.mpr
    (mul_ne_zero d.ne (lt_max_of_lt_left (neg_pos.mpr d)).ne')
  have p := integral_pos_of_integrable_nonneg_ne_zero (μ:=volume) m
    (m.integrable_of_hasCompactSupport (k.mul_right.neg)) nn v
  rw [integral_neg,test g h z] at p
  exact (integral_nonneg (μ:=μ) (f:=g) (fun _ => le_max_right _ _)).not_gt (neg_pos.mp p)

theorem packet_law [IsFiniteMeasure μ] (c : Continuous f) (k : HasCompactSupport f)
    (test : ∀ g : Space → ℝ, Continuous g → HasCompactSupport g →
      (∫ x, f x * g x) = ∫ x, g x ∂μ) :
    populationLaw volume f = μ := by
  have p := packet_nonneg c k test
  have h : Population volume f :=
    ⟨c.measurable,ae_of_all _ p,c.integrable_of_hasCompactSupport k⟩
  have : IsFiniteMeasure (populationLaw volume f) := h.law_finite
  refine Measure.ext_of_integral_eq_on_compactlySupported fun g => ?_
  rw [populationLaw,integral_withDensity_eq_integral_toReal_smul c.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (p _),smul_eq_mul]
  exact test _ g.continuous g.hasCompactSupport

theorem radial_of_rotation {m : ℝ} (rot : RotationLaw μ m)
    (cf : Continuous f) (sf : HasCompactSupport f)
    (tests : ∀ g : Space → ℝ, Continuous g → HasCompactSupport g →
      (∫ x, f x * g x) = ∫ x, g x ∂μ)
    (x y : Space) (h : ‖x‖ = ‖y‖) : f x = f y := by
  let R := (ℝ ∙ (x-y))ᗮ.reflection
  have e : R x = y := Submodule.reflection_sub h
  let g := f - f ∘ R
  have a : Continuous g := cf.sub (cf.comp R.continuous)
  have b : HasCompactSupport g := sf.sub (sf.comp_homeomorph R.toHomeomorph)
  have eq : (∫ p, f (R p) * g p) = ∫ p, g p ∂μ := by
    have i := tests (g ∘ R.symm) (a.comp R.symm.continuous) (b.comp_homeomorph R.symm.toHomeomorph)
    have j := R.measurePreserving.integral_comp R.toMeasurableEquiv.measurableEmbedding
      (fun p => f p * g (R.symm p))
    have k := (rot.spherical R.symm).integral_comp R.symm.toMeasurableEquiv.measurableEmbedding g
    simp only [LinearIsometryEquiv.symm_apply_apply] at j
    exact j.trans (i.trans k)
  have v : (∫ p, g p * g p) = 0 := by
    have i : Integrable (fun p => f p * g p) := (cf.mul a).integrable_of_hasCompactSupport (μ:=volume) sf.mul_right
    have j : Integrable (fun p => f (R p) * g p) := ((cf.comp R.continuous).mul a).integrable_of_hasCompactSupport (μ:=volume) b.mul_left
    have id (p : Space) : g p * g p = f p * g p - f (R p) * g p :=
      sub_mul _ _ _
    simp_rw [id]
    rw [integral_sub i j,eq,tests g a b,sub_self]
  by_contra u
  have w : g x ≠ 0 := sub_ne_zero.mpr (by simpa only [Function.comp_apply,e] using u)
  exact (integral_pos_of_integrable_nonneg_ne_zero (a.mul a)
    ((a.mul a).integrable_of_hasCompactSupport b.mul_right)
    (fun _ => mul_self_nonneg _) (mul_ne_zero w w)).ne' v

namespace PacketPath

variable {T t : ℝ} {ρ : ℝ → Measure Space}

theorem law (p : PacketPath T ρ) (h : t ∈ Icc 0 T) [IsFiniteMeasure (ρ t)] :
    populationLaw volume (p.f t) = ρ t :=
  packet_law (p.smooth_at t).continuous (p.compact_at t)
    (fun g j _ => p.eval _ h g j.measurable)

def of_tests (f : ℝ → Space → ℝ) (smooth : ContDiff ℝ 1 (Function.uncurry f))
    (compact : HasCompactSupport (Function.uncurry f))
    (radial : ∀ t x y, ‖x‖ = ‖y‖ → f t x = f t y)
    (fin : ∀ t ∈ Icc 0 T, IsFiniteMeasure (ρ t))
    (tests : ∀ t ∈ Icc 0 T, ∀ g : Space → ℝ, Continuous g → HasCompactSupport g →
      (∫ x, f t x * g x) = ∫ x, g x ∂ρ t) : PacketPath T ρ := by
  have c t : Continuous (f t) := smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have k (t) : HasCompactSupport (f t) := by
    apply HasCompactSupport.intro (compact.isCompact.image continuous_snd)
    intro x h
    exact not_ne_iff.mp fun v => h ⟨(t,x),subset_tsupport _ v,rfl⟩
  have p t h := packet_nonneg (c t) (k t) (tests t h)
  refine ⟨f,smooth,compact,radial,p,?_⟩
  intro t ht g _
  have : IsFiniteMeasure (ρ t) := fin t ht
  rw [← packet_law (c t) (k t) (tests t ht),populationLaw,
    integral_withDensity_eq_integral_toReal_smul (c t).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (p _ ht _),smul_eq_mul]

end PacketPath

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
