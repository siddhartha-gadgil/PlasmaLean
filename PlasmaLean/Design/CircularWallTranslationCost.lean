/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTranslatedStep

/-! # Uniform cost of a translated Newton step -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


theorem translation_cost {M γ ε : ℝ} (hm : 1 ≤ M) (pg : 0 < γ) (pe : 0 ≤ ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ E σ : ℝ, 0 ≤ E → 0 < σ → σ ≤ 1 →
    let V := pinCost (E+E*M) γ σ
    let W := pinCost ε γ σ
    let A := E+M*V
    let B := M+M*W
    2*A ≤ K*E/σ^21 ∧ V+2*A*W ≤ K*E/σ^21 ∧ pinCost (A+2*A*B) γ σ ≤ K*E/σ^21 := by
  have pm : 0 < M := by linarith
  let c := 2*(35389440*(2/γ))
  let v := (1+M)*c
  let w := ε*c
  let a := 1+M*v
  let b := M+M*w
  have pc : 0 < c := by unfold c; positivity
  have pv : 0 < v := by unfold v; positivity
  have pw : 0 ≤ w := by unfold w; positivity
  have pa : 0 < a := by unfold a; positivity
  have pb : 0 < b := by unfold b; positivity
  let K := 1+2*a+(v+2*a*w)+(a+2*a*b)*c
  refine ⟨K,by unfold K; linarith [mul_nonneg pa.le pw, mul_pos (show 0 < a+2*a*b by positivity) pc],?_⟩
  intro E σ pE p u V W A B
  let t := 1/σ^7
  have pt : 1 ≤ t := (one_le_div (by positivity : 0 < σ^7)).mpr (pow_le_one₀ p.le u)
  have pt' : 0 < t := by linarith
  have t2 : t ≤ t^2 := by nlinarith
  have t3 : t^2 ≤ t^3 := by nlinarith [mul_le_mul_of_nonneg_left pt (sq_nonneg t)]
  have eq : K*E/σ^21 = K*E*t^3 := by unfold t; ring
  have ev : V = v*E*t := by unfold V pinCost v c t; ring
  have ew : W = w*t := by unfold W pinCost w c t; ring
  have av : A ≤ a*E*t := by
    unfold A a
    rw [ev]
    nlinarith only [mul_le_mul_of_nonneg_left pt pE]
  have bv : B ≤ b*t := by
    unfold B b
    rw [ew]
    nlinarith only [mul_le_mul_of_nonneg_left pt pm.le]
  have nA : 0 ≤ A := by unfold A; rw [ev]; positivity
  have nB : 0 ≤ B := by unfold B; rw [ew]; positivity
  have cost (z : ℝ) : pinCost z γ σ = z*c*t := by unfold pinCost c t; ring
  have nn : 0 ≤ (a+2*a*b)*c := by positivity
  have nw : 0 ≤ 2*a*w := by positivity
  rw [eq]
  refine ⟨?_,?_,?_⟩
  · calc
      2*A ≤ 2*(a*E*t) := by gcongr
      _ = 2*a*E*t := by ring
      _ ≤ K*E*t^3 := by
        have : 2*a ≤ K := by unfold K; linarith
        gcongr
        exact t2.trans t3
  · rw [ev,ew]
    calc
      _ ≤ v*E*t^2+2*(a*E*t)*(w*t) := by gcongr
      _ = (v+2*a*w)*E*t^2 := by ring
      _ ≤ K*E*t^3 := by
        have : v+2*a*w ≤ K := by unfold K; linarith
        gcongr
  · rw [cost]
    calc
      _ ≤ (a*E*t^2+2*(a*E*t)*(b*t))*c*t := by
        have : A ≤ a*E*t^2 := av.trans (by gcongr)
        gcongr
      _ = (a+2*a*b)*c*E*t^3 := by ring
      _ ≤ K*E*t^3 := by
        have : (a+2*a*b)*c ≤ K := by unfold K; linarith
        gcongr

end PlasmaLean.Circular.Construction.Flow.RotationSeries
