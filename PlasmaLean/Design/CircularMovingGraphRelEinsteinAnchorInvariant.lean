/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorTwist

/-! # A necessary local pressure inequality independent of similarity scales -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
namespace Anchor

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped RealInnerProductSpace Interval

variable {t m M β x y D C r R f : ℝ} {S T : MetricSheet t m M β}

theorem metric_cost (h : S.PreparedPair T D C r R f x y) (z : Plane)
    (pt : 0 < t) (pc : 0 < S.g.c z) (pd : 0 < S.g.det z) :
    1.62e25*t*S.g.det z ≤ S.g.c z ^ 2 * S.g.level t z := by
  let u := S.g.root t z (momentum S z)
  let v := S.g.root 0 z (momentum S z)
  obtain ⟨pv,vu,ub,e,k⟩ := values h z pt pc pd
  have pu : 0 < u := pv.trans_le vu
  have pl : 0 < S.g.level t z :=
    pos_of_mul_pos_right ((sq_pos_of_pos pu).trans_le ub) pc.le
  have b := coefficient_bound h z
  rw [e,k,abs_of_pos pt] at b
  change 1.62e25*t*(S.g.det z*S.g.level t z/u^3)*(2/(u+v)) ≤ 1 at b
  have pov : 0 < u+v := add_pos pu pv
  field_simp at b
  have h₁ : 1.62e25*t*S.g.det z * S.g.level t z ≤ (u^2)^2 := by
    linarith only [b,mul_le_mul_of_nonneg_left vu (pow_nonneg pu.le 3)]
  have h₂ := h₁.trans (pow_le_pow_left₀ (sq_nonneg u) ub 2)
  rw [mul_pow] at h₂
  apply le_of_mul_le_mul_right _ pl
  linarith only [h₂]

/-- Squared aspect ratio in terms of the transverse velocity of a
longitude after its meridional component has been removed. -/
theorem transverse {K B : Map3} (imm : ∀ z, Function.Injective (fderiv ℝ K z)) (z : Plane) :
    let g := induced K B
    let a := fderiv ℝ K z (1,0)
    let c := fderiv ℝ K z (0,1)
    let s := -⟪a,c⟫ / ⟪a,a⟫
    g.c z ^ 2 * ‖fderiv ℝ K z (s,1)‖^2 = g.det z * ‖a‖^2 := by
  intro g a c s
  have na : a ≠ 0 := by
    intro e
    have eq := imm z (e.trans (map_zero _).symm)
    simpa using congrArg Prod.fst eq
  have pa := real_inner_self_pos.mpr na
  have eq : fderiv ℝ K z (s,1) = s • a + c := by
    rw [show (s,(1:ℝ)) = s • ((1,0):Plane) + (0,1) by simp,map_add,map_smul]
  rw [eq,norm_add_sq_real,real_inner_smul_left,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  let d := ⟪a,a⟫ * ⟪c,c⟫ - ⟪a,c⟫^2
  change (⟪a,a⟫/d)^2 * (s^2*⟪a,a⟫+2*(s*⟪a,c⟫)+⟪c,c⟫) =
    (⟪c,c⟫/d*(⟪a,a⟫/d)-(-⟪a,c⟫/d)^2)*⟪a,a⟫
  unfold s
  simp only [div_eq_mul_inv]
  field_simp
  ring

theorem aspect {K B : Map3} (imm : ∀ z, Function.Injective (fderiv ℝ K z))
    (h : S.PreparedPair T D C r R f x y) (eq : S.g = induced K B) (pt : 0 < t) (z : Plane) :
    ∃ s : ℝ, 1.62e25*t*‖fderiv ℝ K z (s,1)‖^2 ≤
      (‖B z‖^2+2*t)*‖fderiv ℝ K z (1,0)‖^2 := by
  obtain ⟨c,d⟩ := induced_pos (B := B) imm
  have b := metric_cost h z pt (by rw [eq]; exact c z) (by rw [eq]; exact d z)
  rw [eq] at b
  have e : (induced K B).level t z = ‖B z‖^2+2*t := by
    simp [MetricData.level,induced]
  rw [e] at b
  let a := fderiv ℝ K z (1,0)
  let s := -⟪a,fderiv ℝ K z (0,1)⟫ / ⟪a,a⟫
  refine ⟨s,?_⟩
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (c z))
  have tr : (induced K B).c z ^ 2 * ‖fderiv ℝ K z (s,1)‖^2 =
      (induced K B).det z * ‖a‖^2 := transverse (B := B) imm z
  rw [mul_left_comm,tr]
  change _ ≤ _ * (_ * ‖a‖^2)
  linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg ‖a‖)]


end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
