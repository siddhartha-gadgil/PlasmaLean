/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularEdgeFloor

/-! # A necessary radiation budget for arbitrary positive edge density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Heat
open Fusion DTPlasma

variable {V W S L M χ P F Z : ℝ}

/-- The assumed proton inverse-frequency term uses the squared drift envelope.
This is a property of the model, not a lower estimate for actual drift. -/
theorem inverse_floor {r ν G : ℝ}
    (pv : 0 < V) (pw : 0 < W) (pl : 0 < L) (pr : 0 < r)
    (area : 4*(V+W) ≤ S) (metric : 1/8 ≤ M)
    (pn : 0 < ν) (freq : ν ≤ 1.5e8*r) (grad : 1/3 ≤ G)
    (drift : 15*100^2*G^2/(L^2*ν) ≤ χ)
    (heat : 3*(1e22*r)*keV*0.1*S^2*M*χ/W ≤ P) :
    100*(V+W)^2/(W*L^2) ≤ P := by
  have ps := (show 0 < 4*(V+W) by positivity).trans_le area
  have pm := (by norm_num : (0:ℝ) < 1/8).trans_le metric
  have pg := (by norm_num : (0:ℝ) < 1/3).trans_le grad
  have chi : 15*100^2*(1/3)^2/(L^2*(1.5e8*r)) ≤ χ := by
    apply le_trans _ drift
    gcongr
  apply le_trans _ heat
  unfold keV
  calc
    _ ≤ 3*(1e22*r)*1.602176634e-16*0.1*(4*(V+W))^2*(1/8)*
        (15*100^2*(1/3)^2/(L^2*(1.5e8*r)))/W := by
      field_simp
      nlinarith [sq_nonneg (V+W)]
    _ ≤ _ := by gcongr

theorem ratio_test {sv : ℝ → ℝ} {A B R : ℝ}
    (pv : 0 < V) (pw : 0 < W) (pl : 0 < L)
    (lo : 1.124e-22 ≤ sv 10) (hi : sv 10 ≤ 1.148e-22)
    (pf : 0 ≤ F) (floor : 100*(V+W)^2/(W*L^2) ≤ P)
    (extra : F*(40000*L^2*V) ≤ Z) (rad : 0 ≤ R)
    (aux : A+B ≤ 0.2*(core V).bremsPower 10)
    (balance : 0.9*(core V).alphaPower sv 10 + A+B =
      (core V).bremsPower 10+R+P+Z) :
    100*(V+W)^2/(1309*V*W) < L^2 ∧ F < 0.108*V*W/(V+W)^2 ∧ F < 0.027 := by
  obtain ⟨_,r,_,h,_⟩ := power_margins pv lo hi
  have budget : P+Z < 1309*V := by linarith only [r,h,rad,aux,balance]
  have low := (div_le_iff₀ (by positivity)).mp floor
  have p : P < 1309*V := by
    have nz : 0 ≤ Z := le_trans (by positivity) extra
    linarith
  have l := low.trans_lt (mul_lt_mul_of_pos_right p (by positivity))
  have b := mul_lt_mul_of_pos_right budget (show 0 < W*L^2 by positivity)
  have q : F < 0.108*V*W/(V+W)^2 := by
    rw [lt_div_iff₀ (by positivity)]
    by_contra! bad
    have u := mul_le_mul_of_nonneg_right extra (show 0 ≤ W*L^2 by positivity)
    have a := mul_le_mul_of_nonneg_right bad (show 0 ≤ V*W*(L^2)^2 by positivity)
    have d := sq_nonneg (200*(V+W)^2-1309*V*W*L^2)
    have c := mul_lt_mul_of_pos_right b (sq_pos_of_pos (add_pos pv pw))
    have e := mul_le_mul_of_nonneg_right low (sq_nonneg (V+W))
    have j := mul_le_mul_of_nonneg_right u (sq_nonneg (V+W))
    linarith only [a,d,c,e,j,show 0 < V^2*W^2*L^4 by positivity]
  refine ⟨(div_lt_iff₀ (by positivity)).mpr (by linarith only [l]),q,q.trans_le ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith [sq_nonneg (V-W)]

end PlasmaLean.Circular.Heat
