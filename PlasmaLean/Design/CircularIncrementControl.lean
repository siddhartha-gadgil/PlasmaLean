/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSlack
import Mathlib.Analysis.Real.Pi.Bounds
public import PlasmaLean.Design.CircularDenseTurns
public import PlasmaLean.Design.CircularOneSidedFlow

/-! # Controlling potential increments by finite forward turns -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

open Fields Forms Contract
open scoped RealInnerProductSpace

variable {A : (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] Space)} {F H : ℝ × ℝ → ℝ}
variable {S : Set (ℝ × ℝ)}


variable {q : ℝ × ℝ} {m δ : ℝ}


private theorem nonnegative_turn {x y : ℝ × ℝ} {s : ℝ} {k n : ℤ}
    {ι : ℝ} (hs : 0 ≤ s) (b : ‖y-x‖ ≤ 1)
    (e : ‖(x+s • (ι,1)) - (y+(k • (2*π),n • (2*π)))‖ < 1) : 0 ≤ n := by
  rw [Prod.norm_def] at b e
  have a : y.2-x.2 ≤ 1 := (le_abs_self _).trans (by
    simpa [Real.norm_eq_abs] using (max_le_iff.mp b).2)
  have d : x.2+s-(y.2+n*(2*π)) < 1 := by
    apply lt_of_le_of_lt (le_abs_self _)
    simpa [Real.norm_eq_abs,zsmul_eq_mul] using (max_lt_iff.mp e).2
  by_contra! neg
  have l : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
  nlinarith [Real.pi_gt_three]

private theorem turn_increment {G : ℝ × ℝ → ℝ} {l : ℝ}
    (gx : ∀ x t, G (x+2*π,t) = G (x,t)) (gt : ∀ x t, G (x,t+2*π) = G (x,t)+l)
    (q : ℝ × ℝ) (k n : ℤ) :
    G (q+(k • (2*π),n • (2*π))) = G q + n*l := by
  rcases q with ⟨x,t⟩
  have px : Function.Periodic (fun u => G (u,t+n • (2*π))) (2*π) := fun u => gx u _
  have pt : Function.Periodic (fun u => G (x,u)-u*(l/(2*π))) (2*π) := by
    intro u
    dsimp only
    rw [gt]
    field_simp
    ring
  have a := px.zsmul k x
  have d := pt.zsmul n t
  rw [Prod.mk_add_mk,a]
  rw [zsmul_eq_mul] at d ⊢
  rw [← mul_assoc (n:ℝ)]
  field_simp at d
  apply mul_right_cancel₀ (show π ≠ 0 from pi_ne_zero)
  linarith

theorem increment_control {ι C E ε : ℝ} (irr : Irrational ι)
    (cp : 0 < C) (ep : 0 < E) (pε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space} {F G : ℝ × ℝ → ℝ}
      {m l δ : ℝ}, Continuous A → (∀ q v, ‖A q v‖ ≤ C*‖v‖) → PeriodLift A m F →
      Differentiable ℝ G → (∀ x t, G (x+2*π,t) = G (x,t)) →
      (∀ x t, G (x,t+2*π) = G (x,t)+l) → (∀ x y, |G x-G y| ≤ E*‖x-y‖) →
      l ≤ m → 0 ≤ δ → δ ≤ η → (∀ q, ‖A q (ι,1)‖ ≤ fderiv ℝ G q (ι,1)+δ) →
      ∀ x y, ‖x-y‖ ≤ 1 → F x - F y ≤ G x - G y + ε := by
  let r := min 1 (ε/2/(C+E))
  have rp : 0 < r := lt_min one_pos (by positivity)
  obtain ⟨T,tp,hit⟩ := dense_turns irr rp
  refine ⟨ε/2/T,by positivity,?_⟩
  intro A F G m l δ ca bound h dg gx gt lip ml dp de slope x y near
  obtain ⟨s,hs,k,n,reach⟩ := hit y x
  have nn := nonnegative_turn hs.1 near (reach.trans_le (min_le_left _ _))
  let u := y+s • (ι,1)
  let v := x+(k • (2*π),n • (2*π))
  have err : (C+E)*‖u-v‖ ≤ ε/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < C+E)).mp (reach.le.trans (min_le_right _ _))
  have leg : F v - F u ≤ C*‖u-v‖ := by
    rw [norm_sub_rev]
    exact h.1 _ _ _ (fun z _ => bound z _)
  have cost : G u - G v ≤ E*‖u-v‖ := (le_abs_self _).trans (lip u v)
  have travel := dominated_along ca h.1 dg (ι,1) slope y hs.1
  change F u - G u ≤ _ at travel
  have fee : s*δ ≤ ε/2 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hs.2 dp).trans ((le_div_iff₀ tp).mp de)
  have a : F v = F x + n*m := turn_increment h.2.1 h.2.2 _ _ _
  have b : G v = G x + n*l := turn_increment gx gt _ _ _
  linarith [mul_le_mul_of_nonneg_left ml (show 0 ≤ (n:ℝ) by exact_mod_cast nn)]

end PlasmaLean.Circular.Construction.Flow
