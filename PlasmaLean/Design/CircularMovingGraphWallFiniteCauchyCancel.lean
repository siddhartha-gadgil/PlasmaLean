/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyDefect

/-! # Cancellation in a symmetric pair of transport terms -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {f g B : Space → ℝ}

def lead (B f g : Space → ℝ) (h : ℝ) (a : Fin 3) :=
  ∫ x, (B*f) x * centered h a g x

theorem cancellation (cf : ContDiff ℝ ∞ f) (cg : ContDiff ℝ ∞ g)
    (c : ContDiff ℝ ∞ B) (kf : HasCompactSupport f) (kg : HasCompactSupport g)
    (h : ℝ) (a : Fin 3) :
    lead B f g h a + lead B g f h a = -(∫ x, g x * defect h a B f x) := by
  have i : Integrable (fun x => g x * centered h a (B*f) x) :=
    (cg.continuous.mul (smooth_centered (c.mul cf) h a).continuous).integrable_of_hasCompactSupport
      kg.mul_right
  have j : Integrable (fun x => g x * (B x * centered h a f x)) :=
    (cg.continuous.mul (c.continuous.mul (smooth_centered cf h a).continuous)
      ).integrable_of_hasCompactSupport kg.mul_right
  unfold lead
  rw [by_parts (f:=B*f) (c.continuous.mul cf.continuous) cg.continuous kf.mul_left kg]
  have e : (fun x => g x * defect h a B f x) =
      fun x => g x * centered h a (B*f) x - g x * (B x * centered h a f x) :=
    funext fun _ => mul_sub ..
  rw [e,integral_sub i j,neg_sub,sub_eq_neg_add]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [Pi.mul_apply]
    ring)

section

variable {Ω : Type} {F G V : Ω → Space → ℝ} {h : Ω → ℝ}

theorem paired (p : ∀ o, 0 < h o) (a : Fin 3) (u : Square F) (v : Square G)
    (s : Sup V) (d : Sup (spatial [a] V)) :
    Bounded (fun o => lead (V o) (F o) (G o) (h o) a + lead (V o) (G o) (F o) (h o) a) := by
  have b := (v.product (square_defect p a u s d)).bounded.neg
  refine Eq.mp (congrArg Bounded ?_) b
  funext o
  exact (cancellation (u.smooth o) (v.smooth o) (s.smooth o)
    (u.compact o) (v.compact o) (h o) a).symm

theorem coeff_bound {m : Ω → Space → ℝ} (a : Fin 3)
    (p : Sup m) (d : Sup (spatial [a] m)) (b : Controlled V) :
    Sup (spatial [a] (m*V)) := by
  have e : spatial [a] (m*V) = spatial [a] m * V + m * spatial [a] V :=
    funext fun o => dx_mul a (p.smooth o) (b.smooth o)
  rw [e]
  exact (d.mul (b.small [] (by simp))).add (p.mul (b.small [a] (by simp)))

end

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
