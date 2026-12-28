/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarColumn
public import PlasmaLean.Design.CircularMovingGraphRelColumnKatoInventoryInterfaces
public import PlasmaLean.Design.CircularMovingGraphRelColumnFrontProbe

/-! # A smooth probe decaying along all causal trajectories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

def age (h a : ℝ) (z : ℝ × ℝ) := 5 + (z.1+a*z.2)/h

/-- Both factors are on the decaying part of their profiles whenever
the test is nonzero at a nonnegative time. -/
def test (h : ℝ) (z : ℝ × ℝ) :=
  Front.profile 8 (age h 1 z) * Front.profile 8 (age h (-1) z)

def weight (h v : ℝ) (z : ℝ × ℝ) := -fderiv ℝ (test h) z (1,v)

theorem smooth (h : ℝ) : ContDiff ℝ ∞ (test h) :=
  ((Front.profile_smooth 8).comp (show ContDiff ℝ ∞ (age h 1) by unfold age; fun_prop)).mul
    ((Front.profile_smooth 8).comp (show ContDiff ℝ ∞ (age h (-1)) by unfold age; fun_prop))

theorem nonneg (h : ℝ) (z : ℝ × ℝ) : 0 ≤ test h z :=
  mul_nonneg (Front.profile_pos _ _) (Front.profile_pos _ _)

theorem upper (h : ℝ) (z : ℝ × ℝ) : test h z ≤ exp 1 * exp 1 :=
  mul_le_mul (Front.profile_le _ _) (Front.profile_le _ _) (Front.profile_pos _ _) (exp_pos _).le

theorem support (ph : 0 < h) (pz : 0 ≤ z.1) (a : test h z ≠ 0) :
    z.1 < 4*h ∧ |z.2| < 4*h ∧ 0 ≤ age h 1 z ∧ 0 ≤ age h (-1) z := by
  have u : age h 1 z < 8+1 :=
    lt_of_not_ge fun x => a (by rw [test,Front.profile_off (Or.inr x),zero_mul])
  have v : age h (-1) z < 8+1 :=
    lt_of_not_ge fun x => a (by rw [test,Front.profile_off (Or.inr x),mul_zero])
  unfold age at *
  have b : z.1 + 1*z.2 < 4*h := (div_lt_iff₀ ph).mp (by linarith)
  have c : z.1 + -1*z.2 < 4*h := (div_lt_iff₀ ph).mp (by linarith)
  rw [abs_lt]
  refine ⟨by linarith,⟨by linarith,by linarith⟩,?_,?_⟩ <;>
    rw [← neg_le_iff_add_nonneg',le_div_iff₀ ph] <;> linarith

theorem off (ph : 0 < h) (t : ℝ) (pt : t ∈ Icc 0 T) (x : ℝ) (a : 4*h < |x|) :
    test h (t,x) = 0 :=
  by_contra fun n => a.not_ge (support ph pt.1 n).2.1.le

theorem derivative (h v : ℝ) (z : ℝ × ℝ) :
    weight h v z =
    -(deriv (Front.profile 8) (age h 1 z) * ((1+v)/h) * Front.profile 8 (age h (-1) z) +
      Front.profile 8 (age h 1 z) * (deriv (Front.profile 8) (age h (-1) z) * ((1-v)/h))) := by
  let y := fun t : ℝ => z + t • ((1,v):ℝ × ℝ)
  have y0 : y 0 = z := by simp [y]
  have dy : HasDerivAt y (1,v) 0 := by
    simpa [y] using (((hasDerivAt_id' (0:ℝ)).smul_const ((1,v):ℝ × ℝ)).const_add z)
  have d := ((smooth h).differentiable (by simp) (y 0)).hasFDerivAt.comp_hasDerivAt 0 dy
  have da : HasDerivAt (fun t => (y t).1) 1 0 := dy.fst
  have db : HasDerivAt (fun t => (y t).2) v 0 := dy.snd
  have f (a : ℝ) : HasDerivAt (age h a ∘ y) ((1+a*v)/h) 0 :=
    (((da.add (db.const_mul a)).div_const h).const_add 5)
  have g (a : ℝ) := (((Front.profile_smooth 8).differentiable (by simp) _).hasDerivAt.comp 0 (f a))
  have q := d.unique ((g 1).mul (g (-1)))
  simp only [Function.comp_apply,y0,one_mul,neg_one_mul,← sub_eq_add_neg] at q
  exact congrArg Neg.neg q

theorem weight_zero (hz : test h z = 0) (v : ℝ) : weight h v z = 0 := by
  have q : IsLocalMin (test h) z := Eventually.of_forall fun p => hz.trans_le (nonneg h p)
  simp [weight,q.fderiv_eq_zero]

theorem decay (ph : 0 < h) (pz : 0 ≤ z.1) (hv : |v| ≤ 1) :
    2 * test h z / h ≤ weight h v z := by
  by_cases x : test h z = 0
  · rw [weight_zero x,x,mul_zero,zero_div]
  obtain ⟨_,_,a,b⟩ := support ph pz x
  have p := div_nonneg (show 0 ≤ 1+v by linarith [(abs_le.mp hv).1]) ph.le
  have q := div_nonneg (sub_nonneg.mpr (abs_le.mp hv).2) ph.le
  rw [derivative,test]
  have f := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Front.profile_decay 8 a) p)
      (Front.profile_pos 8 (age h (-1) z))
  have g := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Front.profile_decay 8 b) q)
    (Front.profile_pos 8 (age h 1 z))
  linear_combination f + g

theorem positive (ph : 0 < h) (pz : 0 ≤ z.1) (hv : |v| ≤ 1) :
    0 ≤ weight h v z :=
  (div_nonneg (mul_nonneg (by norm_num) (nonneg _ _)) ph.le).trans (decay ph pz hv)

def floor := 2 * (exp (-8) * exp (-8))

theorem floor_pos : 0 < floor := by unfold floor; positivity

theorem coercive (ph : 0 < h) (a : z.1 ∈ Ioc 0 h) (b : -z.1 < z.2) (c : z.2 < z.1)
    (hv : |v| ≤ 1) : floor/h ≤ weight h v z := by
  apply le_trans _ (decay ph a.1.le hv)
  apply div_le_div_of_nonneg_right _ ph.le
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  apply mul_le_mul (Front.profile_lower _ _) (Front.profile_lower _ _) (exp_pos _).le
    (Front.profile_pos _ _)
  all_goals unfold age
  · exact add_nonneg (by norm_num) (div_nonneg (by linarith) ph.le)
  · linarith [(div_le_iff₀ ph).mpr (show z.1+1*z.2 ≤ 2*h by linarith [a.2])]
  · exact add_nonneg (by norm_num) (div_nonneg (by linarith) ph.le)
  · linarith [(div_le_iff₀ ph).mpr (show z.1+(-1)*z.2 ≤ 2*h by linarith [a.2])]

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
