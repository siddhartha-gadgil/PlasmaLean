/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftTransport

/-! # Weak balance on layers crossed by particle trajectories -/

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

open Material WallVacuum

namespace Drift
open Interior

variable {Ω D E : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B : Space → Space} {x : Space}
    {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space}

/-- Material balance on an interior region D follows from the Eulerian
equations in a larger region Ω, provided particles currently in D
have their entire time histories in Ω. -/
theorem Track.force_law (h : Track Ω P I U) (s : System Ω I B μ p ρ γ N U G)
    (k : Convex ℝ I) (h0 : 0 ∈ I) (d : UniqueDiffOn ℝ I) (ht : t ∈ I)
    (m : ∀ x ∈ D, ∀ r ∈ I, P r ((P t).symm x) ∈ Ω) :
    ForceLaw D B P μ p ρ γ t (G t) (fun x => μ*p*(N t x)^γ) := by
  have sub : D ⊆ Ω := fun x hx => by simpa using m x hx t ht
  refine ⟨fun _ hx => h.magnetic_eq s ht (m _ hx) k h0,?_,(s.flux t ht).mono sub,
    (s.pressure t ht).mono sub,fun x hx => s.div t ht x (sub hx),?_⟩
  · intro y hy
    simp only [h.density_eq s ht (m y hy) k h0]
  intro y hy
  rw [s.momentum t ht y (sub hy), h.density_eq s ht (m y hy) k h0,
    h.acceleration_eq s ht (m y hy) (d t ht)]

variable {φ : Space → ℝ} {c : Space}

theorem Cut.open_band (a : Cut φ D E) (u v : ℝ) : IsOpen (band φ u v) :=
  isOpen_Ioo.preimage a.smooth.continuous

theorem Cut.compact_band (a : Cut φ D E) {u : ℝ} (hu : 0 < u) (v : ℝ) :
    IsCompact (closure (band φ u v)) := by
  apply a.compact.isCompact.of_isClosed_subset isClosed_closure
  exact closure_minimal (fun _ hx => subset_closure (hu.trans hx.1).ne') (isClosed_tsupport _)

/-- The gap between the two margins accounts for displacement
both from the launch and back to it. -/
theorem stay (z : ∀ r ∈ I, Slice φ c P r) (ht : t ∈ I)
    (hx : x ∈ band φ (5/32) (27/32)) (r : ℝ) (hr : r ∈ I) :
    P r ((P t).symm x) ∈ band φ (1/8) (7/8) := by
  have a := (z _ ht).close ((P t).symm x)
  rw [(P t).apply_symm_apply] at a
  obtain ⟨a₁,a₂⟩ := abs_lt.mp a
  obtain ⟨b₁,b₂⟩ := abs_lt.mp ((z _ hr).close ((P t).symm x))
  exact ⟨by linarith only [hx.1,a₂,b₁], by linarith only [hx.2,a₁,b₂]⟩

theorem balance (a : Cut φ D E) (h : Track (band φ (1/8) (7/8)) P I U)
    (s : System (band φ (1/8) (7/8)) I B μ p ρ γ N U G)
    (k : Convex ℝ I) (h0 : 0 ∈ I) (d : UniqueDiffOn ℝ I) (ht : t ∈ I)
    (z : ∀ r ∈ I, Slice φ c P r) :
    Balance (band φ (5/32) (27/32)) B P μ p ρ γ t :=
  (h.force_law s k h0 d ht (fun _ hx => stay z ht hx)).balance
    (a.open_band _ _) (a.compact_band (by norm_num) _)

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
