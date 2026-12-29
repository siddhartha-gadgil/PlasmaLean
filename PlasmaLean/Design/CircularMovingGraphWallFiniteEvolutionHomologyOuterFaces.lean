/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterCollar

/-! # The one-sided shell map determines the physical outer boundary as a set -/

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

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}

variable {m : Paths} {Ω I : Set ℝ} {Φ χ : Space ≃ₜ Space}


/-- The only extra geometric condition to impose on a solution.
It specifies the shell's material map in a one-sided collar and says
nothing about the vacuum chart. -/
def Radial (D E : Set Space) (m : Paths) (t r : ℝ) :=
  ∃ U, IsOpen U ∧ frontier E ⊆ U ∧
    EqOn (m.shell t) (fun y => r • y) (U ∩ (E \ D))

theorem shell_face (d : IsOpen D) (e : IsOpen E) (b : closure D ⊆ E) :
    frontier E = closure (E \ D) \ (E \ D) := by
  rw [e.frontier_eq]
  ext x
  constructor
  · intro hx
    have h : x ∈ (closure D)ᶜ := fun i => hx.2 (b i)
    have k : (closure D)ᶜ ∩ E ⊆ E \ D :=
      fun _ g => ⟨g.2,fun i => g.1 (subset_closure i)⟩
    exact ⟨closure_mono k (isClosed_closure.isOpen_compl.inter_closure ⟨h,hx.1⟩),
      fun v => hx.2 v.1⟩
  intro hx
  have l : closure (E \ D) ⊆ Dᶜ := closure_minimal (sdiff_subset_compl E D) d.isClosed_compl
  exact ⟨closure_mono sdiff_subset hx.1,fun y => hx.2 ⟨y,l hx.1⟩⟩

theorem Radial.labels (h : Radial D E m t r) (d : IsOpen D) (e : IsOpen E)
    (b : closure D ⊆ E) : EqOn (m.shell t) (fun x => r • x) (frontier E) := by
  obtain ⟨U,g,u,k⟩ := h
  intro x hx
  have j := (shell_face d e b).subset hx
  exact k.closure (m.shell t).continuous (continuous_id.const_smul r)
    (g.inter_closure ⟨u hx,j.1⟩)

theorem shell_image (d : IsOpen D) (e : IsOpen E) (b : closure D ⊆ E)
    (h : Φ '' (E \ D) = χ '' (E \ D)) : Φ '' frontier E = χ '' frontier E := by
  rw [shell_face d e b,image_sdiff Φ.injective,image_sdiff χ.injective,Φ.image_closure,
    χ.image_closure,h]

theorem Radial.face (h : Radial D E m t (1+s)) (d : IsOpen D) (e : IsOpen E)
    (b : closure D ⊆ E) (g : m.shell t '' (E \ D) = m.gap t '' (E \ D))
    (a : Ray E W R V δ M) (hs : s ∈ Ioo (-δ) δ) :
    m.gap t '' frontier E = R s '' frontier E := by
  rw [← shell_image d e b g]
  apply EqOn.image_eq
  intro x hx
  exact (h.labels d e b hx).trans (a.applied hs (frontier_subset_closure hx)).symm

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
