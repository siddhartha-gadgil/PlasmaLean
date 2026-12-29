/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyVariation

/-! # Square control for one time step with a varying symmetrizer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {ι : Type} [Fintype ι] {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}

variable {Ω : Type} {u : Ω → Profile ι} {h : Ω → ℝ} {w : List (Fin 3)}

variable {δ : Ω → ℝ}

def step (A : Coeff ι) (h δ : Ω → ℝ) (u : Ω → Profile ι) :=
  fun o => u o + δ o • rhs A (h o) (u o)

theorem step_diff (b : Localized A) (c : RegularFamily u)
    (p : ∀ o, 0 < h o) (δ : Ω → ℝ) (w : List (Fin 3)) (i : ι) (o : Ω) :
    D w (state (step A h δ u) i o) =
      D w (state u i o) + fun x => δ o * D w (rate A h u i o) x := by
  have d : ContDiff ℝ ∞ (rate A h u i o) :=
    (rate_sup b c p (w:=[]) (by simp) i).smooth o
  change D w (state u i o + fun x => δ o * rate A h u i o x) = _
  rw [D_add (g:=fun x => δ o * rate A h u i o x) w ((c i).smooth o)
    (contDiff_const.mul d),D_scale w d]

theorem step_square (b : Localized A) (c : RegularFamily u)
    (p : ∀ o, 0 < h o) (q : ∀ o, h o ≤ 1) (d : ∀ o, |δ o| = h o^2)
    (l : w.length ≤ 8) (i : ι) : Square (spatial w (state (step A h δ u) i)) := by
  have e : Sup (fun o => fun _ : Space => δ o / h o) := by
    refine ⟨fun _ => contDiff_const,1,zero_le_one,fun o _ => ?_⟩
    rw [abs_div,d,abs_of_pos (p o),sq,mul_div_cancel_right₀ _ (p o).ne']
    exact q o
  have z := e.mul_square (rate_scaled b c p q l i)
  refine Eq.mp (congrArg Square ?_) (((c i).sq w l).add z)
  funext o x
  simp only [spatial,Pi.add_apply,Pi.mul_apply,step_diff b c p]
  rw [←mul_assoc,div_mul_cancel₀ _ (p o).ne']

theorem step_metric (s : Symmetric A ν) (c : RegularFamily u)
    (p : ∀ o, 0 < h o) (q : ∀ o, h o ≤ 1) (d : ∀ o, |δ o| = h o^2) (i : ι) :
    Sup (fun o x => (metric ν (step A h δ u) i o x - metric ν u i o x) / δ o) :=
  s.mass_rate (u:=u) (v:=fun o => rhs A (h o) (u o)) (δ:=δ)
    c (rate_sup s.toLocalized c p (w:=[]) (by simp))
    (fun o => by rw [d]; exact sq_pos_of_pos (p o))
    (fun o => by rw [d,sq]; exact (mul_le_of_le_one_right (p o).le (q o)).trans (q o)) i

theorem signed_metric (s : Symmetric A ν) (c : RegularFamily u)
    (p : ∀ o, 0 < h o) (d : ∀ o, |δ o| = h o^2) (i : ι) :
    Sup (fun o x => (δ o / h o^2) * metric ν u i o x) := by
  have e : Sup (fun o => fun _ : Space => δ o / h o^2) := by
    refine ⟨fun _ => contDiff_const,1,zero_le_one,fun o _ => ?_⟩
    rw [abs_div,d,abs_of_pos (sq_pos_of_pos (p o)),div_self (sq_pos_of_pos (p o)).ne']
  exact e.mul (s.mass_sup (u:=u) c i)


end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
