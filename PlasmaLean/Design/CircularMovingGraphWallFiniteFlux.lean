/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteUniform

/-! # Flux constraints at finite deformation -/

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

variable {B V U : Space → Space} {x : Space} {D : Set Space}
variable {p γ h K : ℝ}

open WallVacuum

/-- A square-integrable increment with zero transported cut flux and
zero normal flux. Closed one-forms include all the period tests. -/
structure NullFlux (D : Set Space) (U : Space → Space) : Prop where
  mem : MemLp U 2 (volume.restrict D)
  test : ∀ A, ClosedTest (closure D) A → (∫ x in D, ⟪U x,A x⟫) = 0

/-- The same condition with closedness tested on the region itself.
This version is natural for the plasma advected inside a fixed region. -/
structure Preserved (D : Set Space) (U : Space → Space) : Prop where
  mem : MemLp U 2 (volume.restrict D)
  test : ∀ A : Space → Space, (∃ Ω, IsOpen Ω ∧ closure D ⊆ Ω ∧ ContDiffOn ℝ 1 A Ω) →
    (∀ x ∈ D, fieldCurl A x = 0) → (∫ x in D, ⟪U x,A x⟫) = 0

theorem Preserved.null (u : Preserved D U) : NullFlux D U := by
  refine ⟨u.mem,?_⟩
  rintro A ⟨Ω,o,sub,c,z⟩
  exact u.test A ⟨Ω,o,sub,c⟩ fun x hx => z x (sub (subset_closure hx))

theorem Preserved.work (u : Preserved D U) (s : Side D B) :
    (∫ x in D, ⟪U x,B x⟫) = 0 := u.test B s.ext s.curl

theorem pair_int (m : MemLp U 2 (volume.restrict D)) (n : MemLp B 2 (volume.restrict D)) :
    IntegrableOn (fun x => ⟪U x,B x⟫) D := by
  refine (L2.integrable_inner (𝕜:=ℝ) (m.toLp _) (n.toLp _)).congr ?_
  filter_upwards [m.coeFn_toLp,n.coeFn_toLp] with x hx u
  simp only [hx,u]

theorem square_int (m : MemLp U 2 (volume.restrict D)) :
    IntegrableOn (fun x => ‖U x‖^2) D :=
  (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m

theorem side_mem (s : Side D B) : MemLp B 2 (volume.restrict D) :=
  (shell_mem s.cp s.cont).mono_measure (Measure.restrict_mono subset_closure le_rfl)

theorem NullFlux.orthogonal (u : NullFlux D U) (cp : IsCompact (closure D))
    (m : MemLp B 2 (volume.restrict D)) (h : m.toLp B ∈ (invisibleSpace D)ᗮ) :
    (∫ x in D, ⟪U x,B x⟫) = 0 := by
  have a : u.mem.toLp U ∈ invisibleSpace D := by
    rw [mem_iff cp]
    intro A t
    rw [← u.test A t]
    refine integral_congr_ae ?_
    filter_upwards [u.mem.coeFn_toLp] with x e
    rw [e]
  have e := h (u.mem.toLp _) a
  rw [shell_inner] at e
  refine Eq.trans ?_ e
  refine integral_congr_ae ?_
  filter_upwards [u.mem.coeFn_toLp] with x eq
  rw [eq]

theorem NullFlux.pairings (u : NullFlux D U) (s : Side D B)
    (cv : ContDiff ℝ 1 V) (work : (∫ x in D, ⟪U x,B x⟫) = 0) :
    IntegrableOn (pairing V B U) D ∧ (∫ x in D, pairing V B U x) = 0 := by
  obtain ⟨Ω,op,sub,cb⟩ := s.ext
  have c : ContDiffOn ℝ 1 (fun y => ⟪B y,V y⟫) Ω := cb.inner ℝ cv.contDiffOn
  have cg : ContinuousOn (_root_.gradient (fun y => ⟪B y,V y⟫)) (closure D) :=
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp_continuousOn
      ((c.continuousOn_fderiv_of_isOpen op le_rfl).mono sub)
  have m := (shell_mem s.cp cg).mono_measure
    (Measure.restrict_mono (subset_closure (s:=D)) le_rfl)
  have z := u.orthogonal s.cp m (gradient_visible s.cp s.md op sub c m.coeFn_toLp)
  have i := pair_int u.mem (side_mem s)
  have j := pair_int u.mem m
  refine ⟨i.add j,?_⟩
  unfold pairing
  rw [integral_add i j,work,z,add_zero]

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
