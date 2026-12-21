/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSlitShift

/-! # Angular shifts preserve the interior of the controlled region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

open Real
namespace ComplexMetric

private theorem interior_shift {S : Set Point} (d : Point) (per : ∀ u, u + d ∈ S ↔ u ∈ S)
    (u : Point) : u + d ∈ interior S ↔ u ∈ interior S := by
  have eq : (Homeomorph.addRight d) ⁻¹' S = S := Set.ext per
  change u ∈ (Homeomorph.addRight d) ⁻¹' interior S ↔ _
  rw [Homeomorph.preimage_interior, eq]

theorem Periodic.interior_control {f : ComplexMetric} (h : f.Periodic) (ω : ℝ) (n : ℕ)
    (t x y : ℂ) (v : State5) :
    ((t,(x+2*π,y),v+Setup.turn) ∈ interior (f.region ω n) ↔
      (t,(x,y),v) ∈ interior (f.region ω n)) ∧
    ((t,(x,y+2*π),v) ∈ interior (f.region ω n) ↔
      (t,(x,y),v) ∈ interior (f.region ω n)) := by
  have a : ∀ u : Point, u + ((0,(2*π,0),Setup.turn) : Point) ∈ f.region ω n ↔ u ∈ f.region ω n := by
    rintro ⟨s,⟨a,b⟩,w⟩
    simp only [Prod.mk_add_mk, add_zero]
    exact (h.control ω n s a b w).1
  have b : ∀ u : Point, u + ((0,(0,2*π),0) : Point) ∈ f.region ω n ↔ u ∈ f.region ω n := by
    rintro ⟨s,⟨a,b⟩,w⟩
    simp only [Prod.mk_add_mk, add_zero]
    exact (h.control ω n s a b w).2
  constructor
  · simpa only [Prod.mk_add_mk, add_zero] using interior_shift _ a (t,(x,y),v)
  · simpa only [Prod.mk_add_mk, add_zero] using interior_shift _ b (t,(x,y),v)

end ComplexMetric
end PlasmaLean.Circular.CoilControl.Newton
