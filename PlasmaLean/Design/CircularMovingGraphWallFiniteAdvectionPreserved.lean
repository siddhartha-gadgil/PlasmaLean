/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteAdvectionInvariant

/-! # Preservation of all magnetic flux pairings on a fixed material cell -/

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


variable {D : Set Space} {B A : Space → Space} {T : Space ≃ₜ Space}

namespace MaterialPath

variable {K : Set Space}

theorem pairing (m : MaterialPath D T) (s : Side D B) (no : NoThrough D K B)
    (ext : ∃ Ω, IsOpen Ω ∧ closure D ⊆ Ω ∧ ContDiffOn ℝ 1 A Ω)
    (closed : ∀ x ∈ D, fieldCurl A x = 0) :
    (∫ x in D, ⟪pushField T B x,A x⟫) = ∫ x in D, ⟪B x,A x⟫ := by
  obtain ⟨Ω,op,sub,c⟩ := ext
  obtain ⟨L,a,_,ea⟩ := cut_regular s.cp op sub (by norm_num) c
  obtain ⟨Ω',op',sub',c'⟩ := s.ext
  obtain ⟨X,b,_,eb⟩ := cut_regular s.cp op' sub' (by norm_num) c'
  have d : EqOn X B D := fun _ hx => (eb _ (subset_closure hx)).eq_of_nhds
  have e : EqOn L A D := fun _ hx => (ea _ (subset_closure hx)).eq_of_nhds
  obtain ⟨Φ,id₀,rfl,cp,inv,pos⟩ := m
  have z (t) (ht : t ∈ Icc (0:ℝ) 1) (x) (hx : x ∈ D) : fieldCurl L (Φ t x) = 0 := by
    have h : Φ t x ∈ D := inv t ht ▸ mem_image_of_mem (Φ t) hx
    rw [fieldCurl,(ea _ (subset_closure h)).fderiv_eq]
    exact closed _ h
  have init (x) (_ : x ∈ closure D) : 0 < (fderiv ℝ (Φ 0) x).det := by
    simp [id₀,Homeomorph.refl,ContinuousLinearMap.det]
  rw [pull s cp e d 1 (inv 1 (right_mem_Icc.mpr zero_le_one)) pos,
    invariant s no cp a b d z,
    ← pull s cp e d 0 (inv 0 (left_mem_Icc.mpr zero_le_one)) init,id₀]
  simp [pushField,Homeomorph.refl,ContinuousLinearMap.det]

/-- No boundary identification or size estimate on the slip is required.
The test is closed only in the cell. -/
theorem preserved (m : MaterialPath D T) (s : Side D B) (no : NoThrough D K B) :
    Preserved D (pushField T B - B) := by
  have n := m.push_mem s
  refine ⟨n.sub (side_mem s),?_⟩
  intro A ext z
  have ma : MemLp A 2 (volume.restrict D) := by
    obtain ⟨_,_,sub,c⟩ := ext
    exact (shell_mem s.cp (c.continuousOn.mono sub)).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  simp only [Pi.sub_apply,inner_sub_left]
  rw [integral_sub (pair_int n ma) (pair_int (side_mem s) ma),m.pairing s no ext z,sub_self]

end MaterialPath

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
