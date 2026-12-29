/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftData
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorGlue

/-! # The entire transition fits inside a spatial test patch -/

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

namespace Evolution

open Material WallVacuum Interior
namespace Drift

variable {φ : Space → ℝ} {c : Space} {P : ℝ → Space ≃ₜ Space} {t : ℝ}
    {D E : Set Space} {μ p ρ γ : ℝ} {B V X Z : Space → Space}

def transition (φ : Space → ℝ) := φ ⁻¹' Icc (7/32) (25/32)

def testing (φ : Space → ℝ) := band φ (5/32) (27/32)

theorem Slice.image_transition (h : Slice φ c P t) :
    P t '' transition φ ⊆ testing φ := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,b⟩ := abs_lt.mp (h.close x)
  change φ x ∈ Icc _ _ at hx
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem Cut.compact_transition (d : Cut φ D E) : IsCompact (transition φ) := by
  apply d.compact.isCompact.of_isClosed_subset (isClosed_Icc.preimage d.smooth.continuous)
  intro x h
  apply subset_tsupport
  show φ x ≠ 0
  exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 7/32) h.1)

theorem Cut.testing_open (d : Cut φ D E) : IsOpen (testing φ) :=
  isOpen_Ioo.preimage d.smooth.continuous

theorem Cut.cover (d : Cut φ D E) (h : Slice φ c P t) :
    testing φ ⊆ P t '' (E \ D) := by
  intro y hy
  let x := (P t).symm y
  have g : P t x = y := (P t).apply_symm_apply y
  obtain ⟨a,b⟩ := abs_lt.mp (h.close x)
  rw [g] at a b
  change φ y ∈ Ioo _ _ at hy
  refine ⟨x,⟨d.shell (subset_tsupport _ ?_),?_⟩,g⟩
  · show φ x ≠ 0
    linarith [hy.1]
  intro k
  have e : φ x = 1 := d.core (subset_closure k)
  linarith [hy.2]

end Drift
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
