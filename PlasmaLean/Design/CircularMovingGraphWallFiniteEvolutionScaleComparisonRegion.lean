/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonPoint

/-! # The fixed-volume comparison with a measured pressure history -/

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
namespace Scale
namespace Comparison

open Bath.Burn Bath.Burn.Rel Rel.Mild
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Flight Flight.Species
open Pulse Cuts PhaseData
open Spatial Stress MeteredRun
open scoped NNReal

variable {τ b c perm ξ η k L T Λ t : ℝ} {w : Device τ b} {D : Set Space}
    {P : ℝ → Space ≃ₜ Space} {C δ ρ σ ε : ℝ}

def idealSI (w : Device τ b) (perm L : ℝ) (P : ℝ → Space ≃ₜ Space) (t : ℝ) :=
  magneticUnit perm • field w L P t

def Box (w : Device τ b) (D : Set Space) (ρ σ L T ε η k C : ℝ)
    (P : ℝ → Space ≃ₜ Space) : Prop :=
  RadialPulse w L ρ σ T ε η (k/L) P ∧ 10 ≤ T ∧
  Dilation.back L ⁻¹' D ⊆ quietCore w.v L ∧
  ∃ δ, Bounds w D δ C ∧ |k| * 10 ≤ L*δ

theorem Window.deep (d : Window w D) :
    ∀ᶠ L : ℝ in atTop, Dilation.back L ⁻¹' D ⊆ quietCore w.v L := by
  filter_upwards [MeteredRun.deep w.v d.compact d.cover (SI.light*23)] with L h
  exact fun _ hx => ⟨d.cover (subset_closure hx),h (subset_closure hx)⟩

variable {x : Rel.Kernel.Zone w.a c 1} {y : Rel.Kernel.Zone w.a c 0.9}
    {p : Parameters} {P₀ R N Q l M tol : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun w.v w.H x y perm p P₀ R N Q l s (fun i z => α i/z^3) w.W M Λ tol}

include r in
theorem kinetic_reference (g : w.Protected r) (ht : t ∈ Icc 0 10)
    {z : Space} (hz : z ∈ quietCore w.v (SI.light*Λ)) :
    r.system.B t z = magneticUnit perm • w.v.field w.H (Dilation.back (SI.light*Λ) z) :=
  (g.undisturbed.2 t ht z hz.2).2

end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
