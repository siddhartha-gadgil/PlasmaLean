/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteAuditPull

/-! # An intrinsic period condition on each deformed plasma region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Audit
open FiniteLift WallVacuum

variable {B V X Y Z : Space → Space} {Φ χ : Space ≃ₜ Space} {D W K : Set Space}

/-- Physical plasma fields pairing with each test as the transported reference field does. -/
def PlasmaAllowed (D : Set Space) (Φ : Space ≃ₜ Space) (B Y : Space → Space) : Prop :=
  MemLp Y 2 (volume.restrict (Φ '' D)) ∧
    ∀ A, PlasmaTest (Φ '' D) A →
      (∫ x in Φ '' D, ⟪Y x,A x⟫) = (∫ x in Φ '' D, ⟪pushField Φ B x,A x⟫)

/-- Plasma increments carry their stronger flux condition to the image. -/
theorem push_preserved (h : Preserved D X) (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (c : ContDiff ℝ 2 Φ) (d : ContDiff ℝ 2 Φ.symm) :
    Preserved (Φ '' D) (pushField Φ X) := by
  have a : ContDiff ℝ 1 Φ := c.of_le (by norm_num)
  have b : ContDiff ℝ 1 Φ.symm := d.of_le (by norm_num)
  refine ⟨transport_mem cp md a b h.mem,?_⟩
  intro F f g
  rw [push_pair md a b]
  have z := (show PlasmaTest (Φ '' D) F from ⟨f,g⟩).pull c
  exact h.test _ z.1 z.2

/-- Pull back a flux-preserving increment by the inverse chart. -/
theorem pull_preserved (h : Preserved (Φ '' D) X)
    (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (c : ContDiff ℝ 2 Φ) (d : ContDiff ℝ 2 Φ.symm) :
    Preserved D (pushField Φ.symm X) := by
  have u := push_preserved h (moved_compact Φ cp) (Φ.measurableEmbedding.measurableSet_image' md) d c
  rw [Φ.image_symm,Φ.injective.preimage_image] at u
  exact u

/-- The admissible fields are exactly the pushed fields from arbitrary
square-integrable, flux-preserving reference increments. -/
theorem plasma_iff (s : Side D B) (w : Chart W V Φ) :
    PlasmaAllowed D Φ B Y ↔ ∃ X, Preserved D X ∧ pushField Φ (B+X) = Y := by
  have c : ContDiff ℝ 1 Φ := w.smooth.of_le (by norm_num)
  have d : ContDiff ℝ 1 Φ.symm := w.backward.of_le (by norm_num)
  have m := transport_mem s.cp s.md c d (side_mem s)
  have t := moved_compact Φ s.cp
  constructor
  · intro h
    have n : Preserved (Φ '' D) (Y - pushField Φ B) := by
      refine ⟨h.1.sub m,?_⟩
      intro A ha hz
      have a : PlasmaTest (Φ '' D) A := ⟨ha,hz⟩
      simp only [Pi.sub_apply,inner_sub_left]
      rw [integral_sub (pair_int h.1 (a.mem t)) (pair_int m (a.mem t)),h.2 A a,sub_self]
    refine ⟨_,pull_preserved n s.cp s.md w.smooth w.backward,?_⟩
    have e := push_inverse Φ.symm d c (Y - pushField Φ B)
    rw [Homeomorph.symm_symm] at e
    rw [push_add,e]
    abel
  rintro ⟨X,z,rfl⟩
  have k := push_preserved z s.cp s.md w.smooth w.backward
  rw [push_add]
  refine ⟨m.add k.mem,fun A ha => ?_⟩
  simp only [Pi.add_apply,inner_add_left]
  rw [integral_add (pair_int m (ha.mem t)) (pair_int k.mem (ha.mem t)),k.test A ha.1 ha.2,add_zero]

end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
