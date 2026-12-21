/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGermReal
public import PlasmaLean.Design.CircularGermVector

/-! # Analytic angular immersions carrying a straightened tangent gradient -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open scoped RealInnerProductSpace
open PlasmaLean.Circular.Construction.Flow

structure ImmersedSeed (K B : Map3) (ω : ℝ) where
  ak : AnalyticOnNhd ℝ K univ
  imm : ∀ z, Function.Injective (fderiv ℝ K z)
  kx : ∀ x y, K (x+2*π,y) = K (x,y)
  ku : ∀ x y, K (x,y+2*π) = K (x,y)
  F : Label
  c : ℝ
  af : AnalyticOnNhd ℝ F univ
  fx : ∀ x y, F (x+2*π,y) = F (x,y)
  fu : ∀ x y, F (x,y+2*π) = F (x,y)+2*π*c
  vel : ∀ z, ∃ a : ℝ, 0 < a ∧ fderiv ℝ K z (ω,1) = a • B z
  pot : ∀ z v, ⟪B z,fderiv ℝ K z v⟫ = fderiv ℝ F z v

namespace ImmersedSeed
variable {K B : Map3} {ω : ℝ} (h : ImmersedSeed K B ω)

theorem gradient : surfaceGrad K h.F = B := by
  funext z
  obtain ⟨a,ha,v⟩ := h.vel z
  exact (induced_velocity (h.imm z) v (h.pot z) ha).1

include h in
theorem pos (z) : 0 < (induced K B).e z := by
  obtain ⟨a,_,v⟩ := h.vel z
  apply real_inner_self_pos.mpr
  intro he
  have eq : (ω,1) = (0 : ℝ × ℝ) := h.imm z (by simpa [he] using v)
  simpa using congrArg Prod.snd eq

theorem flow (z) :
    let g := induced K B
    let p := fderiv ℝ h.F z (1,0)
    let q := fderiv ℝ h.F z (0,1)
    0 < g.b z*p + g.c z*q ∧ g.a z*p + g.b z*q = ω*(g.b z*p + g.c z*q) := by
  obtain ⟨a,ha,v⟩ := h.vel z
  have eq := (induced_velocity (h.imm z) v (h.pot z) ha).2
  change 0 < (components (induced K B) h.F z).2 ∧
    (components (induced K B) h.F z).1 = ω*(components (induced K B) h.F z).2
  rw [eq]
  exact ⟨by dsimp; positivity,by dsimp; ring⟩

end ImmersedSeed

end PlasmaLean.Circular.CoilControl.Newton
