/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTracePair

/-! # Thin slab control of noncharacteristic kinetic traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Lateral
open Fields MeasureTheory Set Filter Topology Metric Real
open scoped RealInnerProductSpace ContDiff

variable {x : Space} {T v δ h : ℝ} {U G : Space × ℝ → ℝ} {F : Space × ℝ → Space}
  {ψ : ℝ → ℝ}

variable {D : ℝ → ℝ} {C B : ℝ}

theorem slab_small {W : ℝ → ℝ} (ph : 0 < h)
    (c : Continuous ψ) (k : HasCompactSupport ψ) (p : ∀ s, 0 ≤ ψ s)
    (z : ∀ s, T ≤ s → ψ s = 0) (i : Integrable D) (pn : ∀ᵐ t, 0 ≤ D t)
    (w : ∀ t, 0 ≤ W t) (l : ∀ᵐ t ∂volume.restrict (Icc 0 T), W t ≤ D t + C)
    (neg : ∀ t < 0, W t = 0) (pc : 0 ≤ C) :
    (∫ t, slab h ψ t * W t) ≤ ((∫ t, D t) + h*C)*(∫ t, ψ t) := by
  have m := ((slab_cont c h).integrable_of_hasCompactSupport (μ:=volume) (slab_compact k ph))
  have a := i.mul_const (∫ t, ψ t)
  have b := m.mul_const C
  refine (integral_mono_of_nonneg (ae_of_all _ fun t => mul_nonneg
    (slab_nonneg p ph.le t) (w t)) (a.add b) ?_).trans_eq ?_
  · rw [ae_restrict_iff' measurableSet_Icc] at l
    filter_upwards [pn,l] with t pt lt
    change _ ≤ D t * (∫ y, ψ y) + slab h ψ t * C
    have u := slab_nonneg p ph.le t
    have r : 0 ≤ D t * (∫ y, ψ y) + slab h ψ t * C :=
      add_nonneg (mul_nonneg pt (integral_nonneg p)) (mul_nonneg u pc)
    rcases lt_or_ge t 0 with y|y
    · rw [neg t y,mul_zero]; exact r
    rcases le_total T t with g|g
    · simpa only [slab_zero z ph g,zero_mul] using r
    refine (mul_le_mul_of_nonneg_left (lt ⟨y,g⟩) u).trans ?_
    rw [mul_add,mul_comm _ (D t)]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (slab_le (c.integrable_of_hasCompactSupport k) p ph.le t) pt) le_rfl
  simp only [Pi.add_apply]
  rw [integral_add a b,integral_mul_const,integral_mul_const,slab_mass c k ph]
  ring

theorem side_neg (U : Space × ℝ → ℝ) {t : ℝ} (ht : t < 0) : side x T U t = 0 := by
  unfold side sheet
  apply integral_eq_zero_of_ae
  filter_upwards with y
  exact indicator_of_notMem (show shear x (y,t) ∉ closedBall x T ×ˢ Ioc 0 T from
    fun q => (not_lt_of_ge (sub_nonpos.mpr (ht.le.trans (norm_nonneg _)))) q.2.1) _

def thinCost (v h B C : ℝ) (D : ℝ → ℝ) :=
  ((1+v)*((∫ t, D t) + h*C) + h*(h*B))/h

theorem Inputs.thin_bound (r : Inputs x T v U F 0 G) (ph : 0 < h) (pv : 0 ≤ v)
    (pc : 0 ≤ C) (pb : 0 ≤ B) (i : Integrable D) (pn : ∀ᵐ t, 0 ≤ D t)
    (l : ∀ᵐ t ∂volume.restrict (Icc 0 T), side x T U t ≤ D t + C)
    (b : ∀ᵐ t ∂volume.restrict (Icc 0 T), side x T (fun q => |G q|) t ≤ B)
    (c : Continuous ψ) (k : HasCompactSupport ψ) (p : ∀ s, 0 ≤ ψ s)
    (z : ∀ s, T ≤ s → ψ s = 0) :
    (∫ t, ψ t*((1-v)*side x T U t)) ≤ thinCost v h B C D * ∫ t, ψ t := by
  have a := slab_small ph c k p z i pn (side_nonneg r.pos _ _) l
    (fun _ => side_neg U) pc
  have q := slab_small ph c k p z (D:=fun _ => 0) (C:=B)
    (integrable_zero _ _ _) (ae_of_all _ fun _ => le_rfl)
    (side_nonneg (fun _ => abs_nonneg _) x T)
    (by simpa only [zero_add] using b) (fun _ => side_neg _) pb
  rw [integral_zero,zero_add] at q
  simp_rw [← mul_assoc, mul_comm _ (1-v),mul_assoc (1-v)]
  rw [integral_const_mul,thinCost,div_mul_eq_mul_div,le_div_iff₀ ph]
  linarith only [r.thin_pair ph c k p z,
    mul_le_mul_of_nonneg_left a (show 0 ≤ 1+v by positivity),
    mul_le_mul_of_nonneg_left q ph.le]

end PlasmaLean.Circular.Construction.Flow.Persist.Lateral
