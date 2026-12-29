/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyMiddle

/-! # Commutator bound for centered transport by a varying coefficient -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {Ω : Type} {f g : Ω → Space → ℝ}

variable {h : Ω → ℝ} (a : Fin 3)

theorem Controlled.middle_sup (p : ∀ o, 0 < h o) (u : Controlled f)
    {w : List (Fin 3)} (l : w.length ≤ 4) : Sup (spatial w (middle h a f)) := by
  rw [spatial_middle a h _ u.smooth]
  apply Sup.middle a p (u.sq w (by omega)).smooth
  exact u.small (a::w) (by simp only [List.length_cons]; omega)

theorem Controlled.middle_square (p : ∀ o, 0 < h o) (u : Controlled f)
    {w : List (Fin 3)} (l : w.length ≤ 7) : Square (spatial w (middle h a f)) := by
  rw [spatial_middle a h _ u.smooth]
  apply Square.middle a p (u.sq w (by omega))
  exact u.sq (a::w) (by simp only [List.length_cons]; omega)

theorem flux_sup (p : ∀ o, 0 < h o) (u : Controlled f) (v : Controlled g)
    {w : List (Fin 3)} (l : w.length ≤ 4) : Sup (spatial w (f * middle h a g)) := by
  apply product w u.smooth (fun o => smooth_centered (v.smooth o) (h o) a) Sup.add
  intro s t e
  exact (u.small s (by omega)).mul (v.middle_sup a p (w:=t) (by omega))

def error (h : Ω → ℝ) (a : Fin 3) (w : List (Fin 3)) (f g : Ω → Space → ℝ) :=
  spatial w (f * middle h a g) - f * middle h a (spatial w g)

theorem flux_error (p : ∀ o, 0 < h o) (u : Controlled f) (v : Controlled g)
    {w : List (Fin 3)} (l : w.length ≤ 8) : Square (error h a w f g) := by
  rw [error,←spatial_middle a h w v.smooth]
  apply commutator w u.smooth (fun o => smooth_centered (v.smooth o) (h o) a)
  intro s t e x
  by_cases b : s.length ≤ 5
  · exact (u.small s b).mul_square (v.middle_square a p (w:=t) (by omega))
  exact (u.sq s (by omega)).mul_sup (v.middle_sup a p (w:=t) (by omega))

theorem flux_scaled (p : ∀ o, 0 < h o) (q : ∀ o, h o ≤ 1)
    (u : Controlled f) (v : Controlled g) {w : List (Fin 3)} (l : w.length ≤ 8) :
    Square (fun o x => h o * spatial w (f * middle h a g) o x) := by
  have z : Sup (fun o => fun _ : Space => h o) :=
    ⟨fun _ => contDiff_const,1,zero_le_one,fun o _ =>
      (abs_of_pos (p o)).trans_le (q o)⟩
  have b := z.mul_square (flux_error a p u v l)
  have d := (u.small [] (by simp)).mul_square ((v.sq w l).scaled_middle a p)
  refine Eq.mp (congrArg Square ?_) (b.add d)
  funext o x
  simp only [Pi.add_apply,Pi.mul_apply,error,Pi.sub_apply,middle]
  change _ + f o x * _ = _
  ring


end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
