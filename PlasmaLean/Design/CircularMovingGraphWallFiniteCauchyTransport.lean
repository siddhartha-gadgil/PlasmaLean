/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyCancel

/-! # Each differentiated transport term up to its leading part -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {Ω : Type} {f g : Ω → Space → ℝ}

def cross (m f g : Space → ℝ) := ∫ x, (m x * f x) * g x

theorem cross_int {m f g : Space → ℝ} (s : ContDiff ℝ ∞ m) (c : ContDiff ℝ ∞ f)
    (d : ContDiff ℝ ∞ g) (k : HasCompactSupport f) :
    Integrable (fun x => m x * f x * g x) :=
  ((s.continuous.mul c.continuous).mul d.continuous).integrable_of_hasCompactSupport
    k.mul_left.mul_right

def contribution (h : ℝ) (a : Fin 3) (w : List (Fin 3))
    (m V f g : Space → ℝ) :=
  cross m (D w f) (D w (V * centered h a g))

variable {h : Ω → ℝ} {m V : Ω → Space → ℝ}

theorem lower_terms (p : ∀ o, 0 < h o) (a : Fin 3) (s : Sup m)
    (b : Controlled V) (u : Controlled f) (v : Controlled g)
    {w : List (Fin 3)} (l : w.length ≤ 8) :
    Bounded (fun o => contribution (h o) a w (m o) (V o) (f o) (g o) -
      lead (m o * V o) (D w (f o)) (D w (g o)) (h o) a) := by
  have F := u.sq w l
  have G := v.sq w l
  have z := (s.mul_square F).product (flux_error a p b v l)
  refine Eq.mp (congrArg Bounded ?_) z.bounded
  funext o
  let y := D w (V o * centered (h o) a (g o))
  have d : ContDiff ℝ ∞ y := smooth_D w
    (f:=V o * centered (h o) a (g o)) ((b.smooth o).mul (smooth_centered (v.smooth o) _ _))
  have i := cross_int (s.smooth o) (F.smooth o) d (F.compact o)
  have j := cross_int (m:=m o * V o) ((s.smooth o).mul (b.smooth o)) (F.smooth o)
    (smooth_centered (G.smooth o) (h o) a) (F.compact o)
  unfold contribution lead cross
  erw [←integral_sub i j]
  apply integral_congr_ae
  filter_upwards with x
  change m o x * D w (f o) x * (y x -
    V o x * centered (h o) a (D w (g o)) x) =
      m o x * D w (f o) x * y x - m o x * V o x * D w (f o) x *
        centered (h o) a (D w (g o)) x
  ring

theorem transport {n U : Ω → Space → ℝ}
    (p : ∀ o, 0 < h o) (a : Fin 3) (s : Sup m) (r : Sup n)
    (t : Sup (spatial [a] m)) (b : Controlled V) (c : Controlled U)
    (symm : m*V = n*U) (u : Controlled f) (v : Controlled g)
    {w : List (Fin 3)} (l : w.length ≤ 8) :
    Bounded (fun o => contribution (h o) a w (m o) (V o) (f o) (g o) +
      contribution (h o) a w (n o) (U o) (g o) (f o)) := by
  have x := lower_terms p a s b u v l
  have y := lower_terms p a r c v u l
  have z := paired (V:=m*V) p a (u.sq w l) (v.sq w l) (s.mul (b.small [] (by simp))) (coeff_bound a s t b)
  refine Eq.mp (congrArg Bounded ?_) ((x.add y).add z)
  funext o
  have e : m o * V o = n o * U o := congrFun symm o
  simp only [Pi.add_apply,Pi.mul_apply,spatial,e]
  ring


end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
