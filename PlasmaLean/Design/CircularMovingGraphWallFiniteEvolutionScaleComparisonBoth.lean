/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonCell

/-! # One modulus for the core and the shell up to their moving contact -/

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

namespace Bulk

variable {s : ℝ}

def Plasma (w : Device τ b) := core w.v.S w.v.w

def Inner (w : Device τ b) := core w.v.R w.v.z

structure Both (w : Device τ b) (P : ℝ → Space ≃ₜ Space) (s C : ℝ) : Prop where
  one : Cell (closure (Inner w)) P w.v.F 512696.52288 s C
  two : Cell (closure (Plasma w \ Inner w)) P w.v.G 461426.870592 s C

theorem short_both (w : Device τ b) (h : Evolution.Regular P)
    (e : P 0 = Homeomorph.refl _) :
    ∃ C > (0:ℝ), Both w P 0 C ∧ ∀ᶠ s : ℝ in 𝓝 0, Both w P s C := by
  have a := inner_side w.v
  have b := middle_side w.wall
  obtain ⟨M,p,i⟩ := short_cell h e a.cp (fun _ hx => Homology.regular_closure a hx) 512696.52288
  obtain ⟨N,_,j⟩ := short_cell h e b.cp (fun _ hx => Homology.regular_closure b hx) 461426.870592
  have t : ∀ᶠ s : ℝ in 𝓝 0, Both w P s (max M N) := by
    filter_upwards [i,j] with s u v
    exact ⟨u.mono (le_max_left _ _),v.mono (le_max_right _ _)⟩
  exact ⟨_,p.trans_le (le_max_left _ _),t.self_of_nhds,t⟩

theorem Both.speed (b : Both w P s C) (x : Space) (hx : x ∈ Plasma w) :
    dist (P s x) x ≤ C*|s| := by
  by_cases m : x ∈ Inner w
  · exact b.one.speed x (subset_closure m)
  exact b.two.speed x (subset_closure ⟨hx,m⟩)

theorem short_pulse (h : Homology.Pulse w ρ σ T ε η k P) :
    ∃ C > (0:ℝ), Both w P 0 C ∧ ∀ᶠ s : ℝ in 𝓝 0, Both w P s C :=
  short_both w h.solution.motion.inner h.solution.launch.1

end Bulk
end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
