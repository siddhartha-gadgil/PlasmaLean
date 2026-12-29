/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyChannels

/-! # Bounded pairing of opposite transport channels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {ι : Type} [Fintype ι] {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}

variable {Ω : Type} {u : Ω → Profile ι} {h : Ω → ℝ} {w : List (Fin 3)}

theorem rate_scaled (b : Localized A) (c : RegularFamily u)
    (p : ∀ o, 0 < h o) (q : ∀ o, h o ≤ 1) (l : w.length ≤ 8) (i : ι) :
    Square (fun o x => h o * D w (rate A h u i o) x) := by
  simp_rw [rate_split b c,Finset.mul_sum]
  apply Square.sum (F:=fun a o x => ∑ j, h o * D w (channel A h u a i j o) x)
  intro a _
  apply Square.sum (F:=fun j o x => h o * D w (channel A h u a i j o) x)
  exact fun j _ => flux_scaled a p q (c.coeff b a i j) (c j) l

def piece (A : Coeff ι) (ν : ι → (ι → ℝ) → ℝ) (h : Ω → ℝ) (u : Ω → Profile ι)
    (w : List (Fin 3)) (a : Fin 3) (i j : ι) (o : Ω) :=
  contribution (h o) a w (metric ν u i o) (coeff A u a i j o) (state u i o) (state u j o)

theorem paired_piece (s : Symmetric A ν) (c : RegularFamily u)
    (p : ∀ o, 0 < h o) (l : w.length ≤ 8) (a : Fin 3) (i j : ι) :
    Bounded (fun o => piece A ν h u w a i j o + piece A ν h u w a j i o) :=
  transport (f:=state u i) (g:=state u j) (m:=metric ν u i) (n:=metric ν u j)
    p a (s.mass_sup (u:=u) c i) (s.mass_sup (u:=u) c j) (s.mass_dx (u:=u) c i a)
    (c.coeff s.toLocalized a i j) (c.coeff s.toLocalized a j i)
    (funext fun o => funext fun x => s.symm a i j x (u o x)) (c i) (c j) l

def work (A : Coeff ι) (ν : ι → (ι → ℝ) → ℝ) (h : Ω → ℝ) (u : Ω → Profile ι)
    (w : List (Fin 3)) (i : ι) (o : Ω) :=
  cross (metric ν u i o) (D w (state u i o)) (D w (rate A h u i o))

theorem work_eq (s : Symmetric A ν) (c : RegularFamily u)
    (h : Ω → ℝ) (l : w.length ≤ 8) (i : ι) (o : Ω) :
    work A ν h u w i o = ∑ a, ∑ j, piece A ν h u w a i j o := by
  let F := fun a j x => metric ν u i o x * D w (state u i o) x *
    D w (channel A h u a i j o) x
  have g (a j) : Integrable (F a j) :=
    cross_int (m:=metric ν u i o) ((s.mass_sup (u:=u) c i).smooth o)
      (((c i).sq w l).smooth o) (smooth_D w (channel_smooth s.toLocalized c h a i j o))
      (((c i).sq w l).compact o)
  rw [work,cross,rate_split s.toLocalized c]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (f:=fun a x => ∑ j, F a j x)
    (fun a _ => integrable_finsetSum _ (f:=F a) fun j _ => g a j)]
  exact Finset.sum_congr rfl fun a _ => integral_finsetSum _ (f:=F a) fun j _ => g a j


end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
