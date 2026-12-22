/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallFrozen

/-! # Weighted angular integrals from equality of the cut fluxes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


abbrev BoxPoint := ℝ × Plane

def cutBox (h : ℝ) : Set BoxPoint :=
  Icc 0 h ×ˢ Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π)

def SameCuts (h : ℝ) (W Z : BoxPoint → BoxPoint) : Prop :=
  (∀ x ∈ Icc (0:ℝ) (2*π),
    (∫ r in Icc 0 h, ∫ y in Icc (0:ℝ) (2*π), (W (r,x,y)).2.1) =
      ∫ r in Icc 0 h, ∫ y in Icc (0:ℝ) (2*π), (Z (r,x,y)).2.1) ∧
  (∀ y ∈ Icc (0:ℝ) (2*π),
    (∫ r in Icc 0 h, ∫ x in Icc (0:ℝ) (2*π), (W (r,x,y)).2.2) =
      ∫ r in Icc 0 h, ∫ x in Icc (0:ℝ) (2*π), (Z (r,x,y)).2.2)

theorem compact_cutBox (h : ℝ) : IsCompact (cutBox h) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

private theorem box_order {h : ℝ} {f : BoxPoint → ℝ} (cf : ContinuousOn f (cutBox h)) :
    (∫ p in cutBox h, f p) =
      (∫ x in Icc (0:ℝ) (2*π), ∫ r in Icc 0 h, ∫ y in Icc (0:ℝ) (2*π), f (r,x,y)) ∧
    (∫ p in cutBox h, f p) =
      (∫ y in Icc (0:ℝ) (2*π), ∫ r in Icc 0 h, ∫ x in Icc (0:ℝ) (2*π), f (r,x,y)) := by
  have i := cf.integrableOn_compact (μ := volume) (compact_cutBox h)
  unfold IntegrableOn at i
  rw [cutBox, Measure.volume_eq_prod ℝ Plane, ← Measure.prod_restrict,
    Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at i ⊢
  rw [integral_prod_symm _ i]
  constructor
  · rw [integral_prod _ i.integral_prod_right]
    refine setIntegral_congr_fun measurableSet_Icc ?_
    intro x hx
    have c : ContinuousOn (fun p : ℝ × ℝ => f (p.1,x,p.2))
        (Icc 0 h ×ˢ Icc (0:ℝ) (2*π)) :=
      cf.comp (by fun_prop) (fun _ hp => ⟨hp.1,hx,hp.2⟩)
    have j := c.integrableOn_compact (μ := volume.prod volume)
      (isCompact_Icc.prod isCompact_Icc)
    rw [IntegrableOn, ← Measure.prod_restrict] at j
    exact (integral_integral_swap (f := fun r y => f (r,x,y)) j).symm
  · rw [integral_prod_symm _ i.integral_prod_right]
    refine setIntegral_congr_fun measurableSet_Icc ?_
    intro y hy
    have c : ContinuousOn (fun p : ℝ × ℝ => f (p.1,p.2,y))
        (Icc 0 h ×ˢ Icc (0:ℝ) (2*π)) :=
      cf.comp (by fun_prop) (fun _ hp => ⟨hp.1,hp.2,hy⟩)
    have j := c.integrableOn_compact (μ := volume.prod volume)
      (isCompact_Icc.prod isCompact_Icc)
    rw [IntegrableOn, ← Measure.prod_restrict] at j
    exact (integral_integral_swap (f := fun r x => f (r,x,y)) j).symm

theorem SameCuts.integral {h : ℝ} {W Z : BoxPoint → BoxPoint} (cuts : SameCuts h W Z)
    (cw : ContinuousOn W (cutBox h)) (cz : ContinuousOn Z (cutBox h)) (b c : ℝ) :
    (∫ p in cutBox h, b*(W p).2.1 + c*(W p).2.2) =
      ∫ p in cutBox h, b*(Z p).2.1 + c*(Z p).2.2 := by
  have i {f : BoxPoint → ℝ} (cf : ContinuousOn f (cutBox h)) :
      Integrable f (volume.restrict (cutBox h)) := cf.integrableOn_compact (compact_cutBox h)
  rw [integral_add ((i cw.snd.fst).const_mul b) ((i cw.snd.snd).const_mul c),
    integral_add ((i cz.snd.fst).const_mul b) ((i cz.snd.snd).const_mul c)]
  simp only [integral_const_mul]
  rw [(box_order cw.snd.fst).1, (box_order cz.snd.fst).1,
    (box_order cw.snd.snd).2, (box_order cz.snd.snd).2]
  exact congrArg₂ (· + ·)
    (congrArg (b * ·) (setIntegral_congr_fun measurableSet_Icc cuts.1))
    (congrArg (c * ·) (setIntegral_congr_fun measurableSet_Icc cuts.2))

end PlasmaLean.Circular.Construction.Flow.Persist
