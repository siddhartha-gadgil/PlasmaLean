/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularVectorJet

/-! # Derivative and size bounds for the vector correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation



open PolynomialField Vacuum Design.RationalStellarator Real Rotation

theorem PlaneJet.size {n : ℕ} {d A : ℝ} {v : ℝ → Plane}
    (a : PlaneJet n d A v) (t : ℝ) : ‖v t‖ ≤ A := by
  rw [Prod.norm_def]
  exact max_le (a.1.size t) (a.2.size t)

theorem correction_jet {n : ℕ} {d M A : ℝ} {W : ℝ → Plane} {ξ η g : ℝ → ℝ}
    (hd : 1 ≤ d) (jw : PlaneJet n d M W) (jg : Jet n 0 d M g)
    (jx : Jet n 0 d A ξ) (jy : Jet n 0 d A η) :
    PlaneJet n d (2*2^n*M*A) (correction W ξ (fun x => g x*η x)) := by
  simp only [PlaneJet,correction,up,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,mul_zero,add_zero,mul_one]
  constructor
  · apply (jx.mul jw.1 hd).weaken hd le_rfl
    have := jx.nonneg
    have := jg.nonneg
    rw [show (2:ℝ)*2^n*M*A = 2^n*A*M + 2^n*A*M by ring]
    exact le_add_of_nonneg_right (by positivity)
  · rw [show (2:ℝ)*2^n*M*A = 2^n*A*M + 2^n*M*A by ring]
    exact (jx.mul jw.2 hd).add (jg.mul jy hd)

end PlasmaLean.Circular.Construction.Flow.CircleEquation
