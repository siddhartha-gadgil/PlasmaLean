/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnOrdinaryFloor

/-! # Ordinary weights in the two-point entropy estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Multiplier
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species
open Absorption

variable {ε η R T M L : ℝ} {v : ℝ → ℝ} {U : ℝ → Y → ℝ}

theorem ordinary_meas (m : Measurable (Function.uncurry U)) (w : Variation.Weight ε v)
    (h : 0 < η) (q : η ≤ ε) (R : ℝ) :
    Measurable (Function.uncurry (ordinary R η v U)) := by
  have e : Function.uncurry (ordinary R η v U) =
      fun z => η * FrontPair.base R η (fun x => v ‖x‖) U z := by
    funext z
    simp only [Function.uncurry,ordinary,FrontPair.base,Variation.base,FrontPair.kernel]
    split
    · field_simp
    rw [mul_zero]
  rw [e]
  exact (FrontPair.base_meas R η m
    (((w.cont (h.trans_le q)).comp continuous_norm).measurable)).const_mul _

theorem ordinary_le (w : Variation.Weight ε v) (R η : ℝ) (U : ℝ → Y → ℝ)
    (t : ℝ) (x : Y × Y) :
    ordinary R η v U t x ≤ Variation.pair η v (U t) (FrontPair.J η) x + ordinaryFloor R η v x := by
  by_cases a : ‖x.1.2‖ < R
  · simp only [ordinary,ite_eq_left a,Variation.pair,ordinaryFloor,tailAt,
      indicator_of_mem (mem_ball_zero_iff.mpr a),FrontPair.tail,Variation.base,FrontPair.cost]
    exact le_of_eq (by ring)
  simp only [ordinary,ite_eq_right a,ordinaryFloor,tailAt,
    indicator_of_notMem (mt mem_ball_zero_iff.mp a),mul_zero,zero_mul,add_zero]
  exact mul_nonneg (mul_nonneg (w.base_nonneg _) (FrontPair.J_pos _ _)) (abs_nonneg _)

def ordinaryPrice (R : ℝ) := Variation.slope + (∫ z, beta z) * radialPrice R

theorem ordinaryPrice_pos (p : 0 < R) : 0 ≤ ordinaryPrice R :=
  add_nonneg Variation.slope_pos.le
    (mul_nonneg (integral_nonneg fun z => (beta_pos z).le) (radialPrice_nonneg p))

private theorem numeric {x y u v : ℝ} (a : x ≤ Variation.slope * u)
    (b : y ≤ (∫ x, beta x) * radialPrice R * v) (p : 0 < R) (i : 0 ≤ u) (j : 0 ≤ v) :
    x+y ≤ ordinaryPrice R * (v+u) := by
  have z : 0 ≤ (∫ x, beta x)*radialPrice R := mul_nonneg (integral_nonneg fun x => (beta_pos x).le) (radialPrice_nonneg p)
  refine (add_le_add a b).trans ?_
  unfold ordinaryPrice
  rw [add_mul Variation.slope]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left j) Variation.slope_pos.le)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right i) z)

private theorem dominate (m : Measurable (Function.uncurry U)) (t : ℝ)
    (w : Variation.Weight ε v) (h : 0 < η) (q : η ≤ ε)
    (i : Integrable (Variation.pair η v (U t) (FrontPair.J η)))
    (a : Integrable (ordinaryFloor R η v)) :
    Integrable (ordinary R η v U t) ∧ (∫ x, ordinary R η v U t x) ≤
      (∫ x, Variation.pair η v (U t) (FrontPair.J η) x) + ∫ x, ordinaryFloor R η v x := by
  have u := (ordinary_meas m w h q R).comp (show Measurable (fun x : Y × Y => (t,x)) from measurable_const.prodMk measurable_id)
  change Measurable (ordinary R η v U t) at u
  have y := (i.add a).mono' u.aestronglyMeasurable (ae_of_all _ fun x =>
    (Real.norm_of_nonneg (ordinary_pos w R η U t x)).le.trans (ordinary_le w R η U t x))
  exact ⟨y,(integral_mono y (i.add a) (ordinary_le w R η U t)).trans_eq (integral_add i a)⟩

theorem ordinary_slot (m : Measurable (Function.uncurry U)) (t : ℝ)
    (f : Variation.Slot L M (U t)) (p : 0 < R) (w : Variation.Weight ε v)
    (h : 0 < η) (q : η ≤ ε) (b : ε ≤ 1) :
    Integrable (ordinary R η v U t) ∧ (∫ x, ordinary R η v U t x) ≤
      ordinaryPrice R * (1 + log (1/ε) + Variation.A η v (U t)) := by
  have e := h.trans_le q
  have j := open_kernel h
  have i := (f.pair_formula w h q b j).1
  obtain ⟨a,l⟩ := floor_price p w h q b
  obtain ⟨j₁,j₂⟩ := dominate m t w h q i a
  refine ⟨j₁,j₂.trans ?_⟩
  have o := f.replace w h q b j
  rw [(FrontPair.J_one h).2,mul_one] at o
  have g := log_nonneg ((one_le_div e).mpr b)
  have v₁ := Variation.A_nonneg w h (U t)
  exact numeric o l p v₁ (by positivity)

theorem ordinary_joint (m : Measurable (Function.uncurry U))
    (f : ∀ t, Variation.Slot L M (U t)) (w : Variation.Weight ε v)
    (h : 0 < η) (q : η ≤ ε) (b : ε ≤ 1) (p : 0 < R) (T : ℝ) :
    JointInt T (ordinary R η v U) := by
  have a := Variation.pair_time (T:=T) m (ae_of_all _ f) w h q b (open_kernel h)
  have i := (floor_price p w h q b).1
  have j : Integrable (fun _ => (1:ℝ)) (volume.restrict (Ioc 0 T)) := integrable_const _
  have k := j.mul_prod i
  simp only [one_mul] at k
  refine (a.add k).mono' (ordinary_meas m w h q R).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  exact (Real.norm_of_nonneg (ordinary_pos w R η U x.1 x.2)).le.trans (ordinary_le w R η U x.1 x.2)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Multiplier
