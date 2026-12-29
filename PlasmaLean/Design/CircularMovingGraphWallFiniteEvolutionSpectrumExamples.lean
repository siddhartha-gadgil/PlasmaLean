/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionSpectrumWeight

/-! # The logarithmic and fractional Fourier criteria -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths}

namespace Spectrum

variable {f g : Label} {ε δ : ℝ} {S : Finset FaceMode}

theorem diverges : Tendsto (fun k => Frequency.R k 0) cofinite atTop := by
  have t : Tendsto (fun k => 1 / Frequency.R k 0 ^ 4) cofinite (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tail_summable.tendsto_cofinite_zero,
      Eventually.of_forall fun k => one_div_pos.mpr (pow_pos (FiniteLift.positive k) _)⟩
  have p : Tendsto (fun k => Frequency.R k 0 ^ 4) cofinite atTop := by
    simpa only [Pi.inv_def,one_div,inv_inv] using t.inv_tendsto_nhdsGT_zero
  refine Filter.tendsto_atTop.mpr ?_
  intro b
  filter_upwards [p.eventually (eventually_ge_atTop (b^4))] with k h
  by_contra! e
  exact h.not_gt (pow_lt_pow_left₀ e (FiniteLift.positive k).le (by norm_num))

include u

/-- A logarithmic factor over the seventh moment suffices. -/
theorem logarithmic (pm : 0 ≤ μ) (pp : 0 ≤ p) (pq : 0 ≤ q) :
    ∃ δ > (0:ℝ), ∀ ε ∈ Ioc (0:ℝ) δ, ∀ R : ℝ,
      Protected v H W μ p q i o Ψ ε (BoundedBy (fun k => log (Frequency.R k 0)) R) := by
  obtain ⟨δ,l,e⟩ := weighted_no_exit u pm pp pq
  exact ⟨δ,l,fun _ pe => e _ pe _ (fun k => Real.log_nonneg (one_le k 0))
    (Real.tendsto_log_atTop.comp diverges)⟩

theorem fractional (pm : 0 ≤ μ) (pp : 0 ≤ p) (pq : 0 ≤ q) :
    ∃ δ > (0:ℝ), ∀ ε ∈ Ioc (0:ℝ) δ, ∀ α > (0:ℝ), ∀ R : ℝ,
      Protected v H W μ p q i o Ψ ε (BoundedBy (fun k => Frequency.R k 0 ^ α) R) := by
  obtain ⟨δ,l,e⟩ := weighted_no_exit u pm pp pq
  exact ⟨δ,l,fun _ pe _ a => e _ pe _ (fun k => Real.rpow_nonneg (FiniteLift.positive k).le _)
    ((tendsto_rpow_atTop a).comp diverges)⟩

end Spectrum

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
