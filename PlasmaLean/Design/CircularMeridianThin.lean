/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPathRadius
public import PlasmaLean.Design.CircularMeridianGeometry
public import PlasmaLean.Sanity.FilamentVacuum

/-! # A vacuum neighbourhood for transport of the linking period -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Real Fields Vacuum Set Construction.Flow Construction.Flow.PhaseData Forms

def Thin (R z : ℝ → ℝ → ℝ) : Prop :=
  ∀ p, ‖torusMap R z p - Axis.circle p.2‖ < 1

theorem thin_of_radius {R z : ℝ → ℝ → ℝ} (pos : ∀ x t, 0 < R x t)
    (small : ∀ p, torusRadius R z p < 1) : Thin R z := by
  rintro ⟨x,t⟩
  have e : torusMap R z (x,t) = Axis.position t (R x t-1) (z x t) := by
    unfold torusMap
    simpa using cyl_position t (R x t-1,z x t)
  have eq : torusRadius R z (x,t) = dist (torusMap R z (x,t)) (Axis.circle t) := by
    unfold torusRadius
    rw [e, axis_distance t (R x t-1,z x t) (by simpa using pos x t)]
    have sq := axis_dist_sq t t (R x t-1,z x t)
    simp only [sub_self,cos_zero,mul_zero,add_zero] at sq
    rw [← sq,Real.sqrt_sq dist_nonneg]
  rw [dist_eq_norm] at eq
  exact eq ▸ small (x,t)

theorem link_vacuum (μ I : ℝ) :
    Vacuum.VacuumField (range link)ᶜ (filamentField μ I link 0 (2*π)) := by
  have ok : LoopOK ∅ link := link_ok (by simp)
  apply Sanity.filamentField_vacuumField' _ _ _ _ _ ok.compact.isClosed.isOpen_compl
  · exact fun t _ => ok.1.differentiable (by simp) t
  · exact (ok.1.continuous_deriv (by simp)).continuousOn
  · exact fun x hx t _ => sub_ne_zero.mpr (fun e => hx ⟨t,e.symm⟩)
  · simpa using (ok.2.1 0).symm

theorem link_off {x : Space} {t : ℝ} (h : ‖x - Axis.circle t‖ < 1) :
    x ∈ (range link)ᶜ := by
  rintro ⟨s,rfl⟩
  rw [norm_sub_rev] at h
  exact h.not_ge (link_clear t s)

end PlasmaLean.Circular.CoilControl
