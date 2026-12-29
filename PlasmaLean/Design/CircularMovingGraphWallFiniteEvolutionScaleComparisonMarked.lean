/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonScaled

/-! # The same global bounds apply to every marked realization -/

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

variable {x : Rel.Kernel.Zone w.a c 1} {y : Rel.Kernel.Zone w.a c 0.9}
    {p : Parameters} {P₀ R N Q l M tol : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun w.v w.H x y perm p P₀ R N Q l s (fun i z => α i/z^3) w.W M Λ tol}

variable {U B₀ E₀ Z : ℝ}

theorem increase {G : Type} [NormedAddCommGroup G] {z : Space → G} {A B : ℝ}
    (a : 0 < L) (b : A ≤ B) (h : MeteredRun.SquareBound D L A z) :
    MeteredRun.SquareBound D L B z :=
  ⟨h.1,h.2.trans (div_le_div_of_nonneg_right b a.le)⟩

/-- Use the constants supplied before choosing length by ten_second_scaled.
Only the last two scalar tests come from the kinetic selector. -/
theorem Joint.marked {B : Set Space} {lo hi J B₁ Z₁ : ℝ}
    {plan : PulsePlan x y (Inner w) (Plasma w) w.W B lo hi M Λ}
    (h : Joint w D ρ σ T ε η k C U (SI.light*Λ) P)
    (m : w.Marked plan E₀ B₀ Z J r)
    (b : B₀/(SI.light*Λ) < B₁/(SI.light*Λ)) (z : Z/(SI.light*Λ) < Z₁/(SI.light*Λ)) :
    Compared r P (2*(B₁ + ‖magneticUnit perm‖^2*U)) (2*(Z₁+U)) := by
  obtain ⟨_,q⟩ := m.2 0
  have a := h.interior.1.length
  have i := (div_lt_div_iff_of_pos_right a).mp b
  have j := (div_lt_div_iff_of_pos_right a).mp z
  intro t ht
  obtain ⟨f,g⟩ := h.compare q.electromagnetic q.pressure t ht
  exact ⟨increase a (by linarith only [i]) f,
    fun X Y hx hy => increase a (by linarith only [j]) (g X Y hx hy)⟩

end Bulk
end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
