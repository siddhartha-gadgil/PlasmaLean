/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteReducedExplicit

/-! # Logarithmic and fractional margins above order four -/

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

namespace Reduced

open Material WallVacuum FiniteLift

open Evolution

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths}


include u

/-- A logarithmic factor over the fourth moment suffices. -/
theorem logarithmic (pm : 0 ≤ μ) (pp : 0 ≤ p) (pq : 0 ≤ q) :
    ∃ δ > (0:ℝ), ∀ ε ∈ Ioc (0:ℝ) δ, ∀ R : ℝ,
      Protected v H W μ p q i o Ψ ε (BoundedBy (fun k => log (Frequency.R k 0)) R) := by
  obtain ⟨δ,l,e⟩ := weighted_no_exit u pm pp pq
  exact ⟨δ,l,fun _ pe => e _ pe _ (fun k => Real.log_nonneg (one_le k 0))
    (Real.tendsto_log_atTop.comp Evolution.Spectrum.diverges)⟩

theorem fractional (pm : 0 ≤ μ) (pp : 0 ≤ p) (pq : 0 ≤ q) :
    ∃ δ > (0:ℝ), ∀ ε ∈ Ioc (0:ℝ) δ, ∀ α > (0:ℝ), ∀ R : ℝ,
      Protected v H W μ p q i o Ψ ε (BoundedBy (fun k => Frequency.R k 0 ^ α) R) := by
  obtain ⟨δ,l,e⟩ := weighted_no_exit u pm pp pq
  exact ⟨δ,l,fun _ pe _ a => e _ pe _ (fun k => Real.rpow_nonneg (FiniteLift.positive k).le _)
    ((tendsto_rpow_atTop a).comp Evolution.Spectrum.diverges)⟩

end Reduced
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
