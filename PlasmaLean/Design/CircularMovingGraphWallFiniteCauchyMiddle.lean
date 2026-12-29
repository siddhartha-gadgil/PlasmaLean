/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyCentered

/-! # Uniform central difference estimates for varying step sizes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {Ω : Type} {f g : Ω → Space → ℝ}

variable {h : Ω → ℝ} (a : Fin 3)

def middle (h : Ω → ℝ) (a : Fin 3) (f : Ω → Space → ℝ) :=
  fun o => centered (h o) a (f o)

theorem spatial_middle (h : Ω → ℝ) (w : List (Fin 3))
    (c : ∀ o, ContDiff ℝ ∞ (f o)) :
    spatial w (middle h a f) = middle h a (spatial w f) :=
  funext fun o => D_centered w (c o) (h o) a

theorem Sup.middle (p : ∀ o, 0 < h o) (c : ∀ o, ContDiff ℝ ∞ (f o))
    (b : Sup (spatial [a] f)) : Sup (Hyperbolic.middle h a f) := by
  obtain ⟨B,q,t⟩ := b.bound
  exact ⟨fun o => smooth_centered (c o) _ a,B,q,fun o x => centered_sup a x (c o) (p o) (t o)⟩

theorem Square.middle (p : ∀ o, 0 < h o) (c : Square f)
    (b : Square (spatial [a] f)) : Square (Hyperbolic.middle h a f) := by
  obtain ⟨B,q,t⟩ := b.bound
  exact ⟨fun o => smooth_centered (c.smooth o) _ a,
    fun o => compact_center (c.compact o) _ a,B,q,
    fun o => (centered_mass a (c.smooth o) (c.compact o) (p o)).trans (t o)⟩

theorem Square.scaled_middle (p : ∀ o, 0 < h o) (c : Square f) :
    Square (fun o x => h o * centered (h o) a (f o) x) := by
  have e : (fun o x => h o * centered (h o) a (f o) x) =
      (fun _ : Ω => fun _ : Space => (2:ℝ)⁻¹) *
      ((fun o x => f o (x + h o • coordVec a)) -
       (fun o x => f o (x + -(h o • coordVec a)))) := by
    funext o x
    simp only [centered,Pi.mul_apply,Pi.sub_apply,sub_eq_add_neg (a:=x)]
    have := p o
    field_simp
  rw [e]
  exact (Sup.const _).mul_square
    ((c.shift (fun o => h o • coordVec a)).sub (c.shift (fun o => -(h o • coordVec a))))


end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
