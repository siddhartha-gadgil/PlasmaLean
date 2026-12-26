/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingAngularLift
public import PlasmaLean.Design.CircularMovingDualWeights
public import PlasmaLean.Design.CircularMovingCollarProfile

/-! # Half-order coercivity from dual tests and a uniform lift cost -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Filter Topology Fields MeasureTheory Real Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Vacuum
open scoped RealInnerProductSpace



open Newton





open Construction.Flow.Persist.Frequency
variable {ι : Type*} [Fintype ι] {i o : CurvedFace} {h k : Label}

def halfMass (p : ι → ℤ × ℤ) (z : ι → ℝ) := ∑ j, R (p j) 0 * z j ^ 2

private theorem absorb_dual {x N C E : ℝ} (n : 0 ≤ N) (pc : 0 ≤ C) (pe : 0 ≤ E)
    (h : x^2 ≤ 3*(C*N)*E) : x ≤ N/12 + 9*C*E := by
  by_contra! bad
  have t := pow_lt_pow_left₀ bad (by positivity) (by norm_num : (2 : ℕ) ≠ 0)
  nlinarith only [t,h,sq_nonneg (N - 108*C*E)]

def DualTests (i j : CurvedFace) (h : Label) (p : ι → ℤ × ℤ) (z : ι → ℝ) (C : ℝ) :=
  (∑ l, z l ^ 2) ≤ C * weightedRow i h h ∧
  ∀ v : ι → ℝ, ∃ w t : Label,
    AngularLift i j (1,0) w (C * halfMass p v) ∧
    AngularLift i j (0,1) t (C * halfMass p v) ∧
    angularTest h w (1,0) = ∑ l, (p l).1 * z l * v l ∧
    angularTest h t (0,1) = ∑ l, (p l).2 * z l * v l

theorem DualTests.coercive {p : ι → ℤ × ℤ} {z : ι → ℝ} {C E : ℝ}
    (test : DualTests i o h p z C) (pc : 0 ≤ C) (mass : weightedRow i h h ≤ E)
    (bound : ∀ {d w b}, AngularLift i o d w b → angularTest h w d ^ 2 ≤ 3*b*E) :
    halfMass p z ≤ 114*C*E := by
  have pe := (weightedRow_nonneg i h).trans mass
  have pn : 0 ≤ halfMass p z :=
    Finset.sum_nonneg fun l _ => mul_nonneg (zero_le_one.trans (one_le _ _)) (sq_nonneg _)
  have aux {v : ι → ℝ} {d w} (t : AngularLift i o d w (C * halfMass p v))
      (b : halfMass p v ≤ halfMass p z) :
      angularTest h w d ≤ halfMass p z / 12 + 9*C*E :=
    absorb_dual pn pc pe ((bound t).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b pc) (by norm_num)) pe))
  obtain ⟨w,_,t,_,e,_⟩ := test.2 (dualFirst p z)
  obtain ⟨_,v,_,u,_,f⟩ := test.2 (dualSecond p z)
  have a := aux t (dualFirst_bound p z)
  have b := aux u (dualSecond_bound p z)
  rw [e] at a
  rw [f] at b
  have m := test.1.trans (mul_le_mul_of_nonneg_left mass pc)
  unfold halfMass at *
  linarith only [dual_lower p z,a,b,m]

theorem dual_coercivity
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (a : ShapeDerivative i o h k) (ch : ContDiff ℝ 1 h) (ck : ContDiff ℝ 1 k)
    {κ : Type*} [Fintype κ] {p : ι → ℤ × ℤ} {q : κ → ℤ × ℤ} {z : ι → ℝ} {v : κ → ℝ}
    {C D : ℝ} (pc : 0 ≤ C) (pd : 0 ≤ D)
    (t : DualTests i o h p z C) (u : DualTests o i k q v D) :
    halfMass p z + halfMass q v ≤ 114*(C+D)*totalEnergy a a := by
  rw [mul_add,add_mul]
  exact add_le_add
    (t.coercive pc a.parts_le.2.2.2.1 (fun test => test.inner oi oo axis ci co nest a ch))
    (u.coercive pd a.parts_le.2.2.2.2 (fun test => test.outer oi oo axis ci co nest a ck))

end PlasmaLean.Circular.CoilControl.SmoothBoundary
