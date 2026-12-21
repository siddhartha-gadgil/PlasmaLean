/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSlitSymmetry
public import PlasmaLean.Design.CircularSlitControl

/-! # Periodicity of the slit-domain controls -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

open Real
namespace ComplexMetric

open JetData Setup

private theorem control_iff {f : ComplexMetric} {ω : ℝ} {n : ℕ} {t : ℂ} {z : Angles}
    {v : State5} :
    f.Control ω n t z v ↔ f.Good t z (position v) ∧ v.2.2.1 ≠ 0 ∧
    ‖v.2.2.1‖ < cap n ∧ ‖momentum v‖ < cap n ∧ ‖f.curvature t z v‖ < cap n ∧
    (cap n)⁻¹ < (f.curvature t z v).re ∧
    ‖energy (f.H t z) v‖ < cap n ∧ ‖winding ω (f.V t z) v‖ < cap n := by
  constructor
  · exact fun h => ⟨h.good,h.jac,h.j,h.p,h.q,h.lower,h.E,h.R⟩
  · rintro ⟨a,b,c,d,e,g,h,i⟩
    exact ⟨a,b,c,d,e,g,h,i⟩

private theorem good_iff {f : ComplexMetric} {t : ℂ} {z w : Angles} :
    f.Good t z w ↔ DifferentiableAt ℂ f.a (w.1,z.2) ∧
    DifferentiableAt ℂ f.b (w.1,z.2) ∧ DifferentiableAt ℂ f.c (w.1,z.2) ∧
    DifferentiableAt ℂ f.e (w.1,z.2) ∧ f.c (w.1,z.2) ≠ 0 ∧
    f.disc t (w.1,z.2) w.2 ∈ Complex.slitPlane := by
  constructor
  · exact fun h => ⟨h.a,h.b,h.c,h.e,h.nz,h.slit⟩
  · rintro ⟨a,b,c,d,e,g⟩
    exact ⟨a,b,c,d,e,g⟩

private theorem per_diff {F : Angular} {d : Angles} (per : ∀ z, F (z+d) = F z) (z : Angles) :
    DifferentiableAt ℂ F (z+d) ↔ DifferentiableAt ℂ F z := by
  rw [← differentiableAt_comp_add_right, funext per]

theorem Periodic.control {f : ComplexMetric} (h : f.Periodic) (ω : ℝ) (n : ℕ)
    (t x y : ℂ) (v : State5) :
    (f.Control ω n t (x+2*π,y) (v+turn) ↔ f.Control ω n t (x,y) v) ∧
    (f.Control ω n t (x,y+2*π) v ↔ f.Control ω n t (x,y) v) := by
  have dx (F) (m : F ∈ ({f.a,f.b,f.c,f.e} : Set Angular)) :
      DifferentiableAt ℂ F (v.1+2*π,y) ↔ DifferentiableAt ℂ F (v.1,y) := by
    simpa using per_diff (F := F) (d := (2*π,0))
      (fun ⟨a,b⟩ => by simpa using (h.per _ m a b).1) (v.1,y)
  have dy (F) (m : F ∈ ({f.a,f.b,f.c,f.e} : Set Angular)) :
      DifferentiableAt ℂ F (v.1,y+2*π) ↔ DifferentiableAt ℂ F (v.1,y) := by
    simpa using per_diff (F := F) (d := (0,2*π))
      (fun ⟨a,b⟩ => by simpa using (h.per _ m a b).2) (v.1,y)
  obtain ⟨a,u⟩ := h.per f.a (by simp) v.1 y
  obtain ⟨b,w⟩ := h.per f.b (by simp) v.1 y
  obtain ⟨c,r⟩ := h.per f.c (by simp) v.1 y
  obtain ⟨e,d⟩ := h.per f.e (by simp) v.1 y
  simp [control_iff,good_iff,energy,winding,curvature,H,V,Q,root,disc,level,det,
    position,Setup.momentum,turn,a,u,b,w,c,r,e,d,dx,dy]

end ComplexMetric
end PlasmaLean.Circular.CoilControl.Newton
