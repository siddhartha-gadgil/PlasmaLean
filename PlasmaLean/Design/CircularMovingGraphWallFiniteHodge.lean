/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteMoments

/-! # The full vacuum class and its unique minimum in physical space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

open WallVacuum

variable {D W : Set Space} {B X Y V : Space → Space} {Φ : Space ≃ₜ Space}

/-- Physical fields with the transported normal and cut fluxes. -/
def Allowed (D : Set Space) (Φ : Space ≃ₜ Space) (B Y : Space → Space) :=
  Solves (Φ '' D) (fun A => ∫ x in Φ '' D, ⟪pushField Φ B x,A x⟫) Y

theorem push_add (Φ : Space ≃ₜ Space) (B X : Space → Space) :
    pushField Φ (B+X) = pushField Φ B + pushField Φ X := by
  ext1 x
  simp only [pushField,Pi.add_apply,map_add,smul_add]

theorem moved_compact (Φ : Space ≃ₜ Space) (cp : IsCompact (closure D)) :
    IsCompact (closure (Φ '' D)) := by
  rw [← Φ.image_closure]
  exact cp.image Φ.continuous

theorem allowed_iff (s : Side D B) (w : Chart W V Φ) :
    Allowed D Φ B Y ↔ ∃ X, NullFlux D X ∧ pushField Φ (B+X) = Y := by
  have c : ContDiff ℝ 1 Φ := w.smooth.of_le (by norm_num)
  have d : ContDiff ℝ 1 Φ.symm := w.backward.of_le (by norm_num)
  have m := transport_mem s.cp s.md c d (side_mem s)
  have t := moved_compact Φ s.cp
  constructor
  · intro h
    have n := null_difference t m h.1 h.2
    refine ⟨_,n.pull s.cp s.md w.smooth w.backward,?_⟩
    have e := push_inverse Φ.symm d c (Y - pushField Φ B)
    rw [Homeomorph.symm_symm] at e
    rw [push_add,e]
    abel
  rintro ⟨X,z,rfl⟩
  have k := z.push s.cp s.md w.smooth w.backward
  rw [push_add]
  exact ⟨m.add k.mem,k.same t m⟩

/-- The exact Hodge projection on the moved vacuum domain with a
Pythagorean identity for every competing field. Equality here is
almost-everywhere equality of physical fields. -/
theorem least_vacuum (s : Side D B) (w : Chart W V Φ) :
    ∃ y : ShellL2 (Φ '' D), Allowed D Φ B y ∧
      (∀ z : ShellL2 (Φ '' D), Invisible (Φ '' D) z → ⟪y,z⟫ = 0) ∧
      ∀ Y, Allowed D Φ B Y →
        Load.energy (Φ '' D) Y = Load.energy (Φ '' D) y + Load.energy (Φ '' D) (Y-y) ∧
        (Load.energy (Φ '' D) Y = Load.energy (Φ '' D) y ↔ Y =ᵐ[volume.restrict (Φ '' D)] y) := by
  have a : Allowed D Φ B (pushField Φ B) :=
    (allowed_iff s w).mpr ⟨0,(preserved_zero D).null,by rw [add_zero]⟩
  obtain ⟨h,o,p⟩ := Solves.minimum a (moved_compact Φ s.cp)
  exact ⟨_,h.1,o,p⟩

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
