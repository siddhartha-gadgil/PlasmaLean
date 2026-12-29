/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleRadialMotion

/-! # Prescribed physical duration of compression and expansion at fixed densities -/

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

open Stress Homology

variable {τ b : ℝ} (w : Device τ b) {ρ σ γ ε η a S T L e t s : ℝ} (pl : 0 < L)
    {P : ℝ → Space ≃ₜ Space}

variable {k : ℝ}

/-- One reference time and one reference family serve at every
positive spatial scale. The physical rate is the reference rate
divided by the length. Both tolerances are absolute. -/
theorem radial_family (pr : 0 < ρ) (ps : 0 < σ) :
    ∃ T > (0:ℝ), ∃ P : ℝ → ℝ → Space ≃ₜ Space,
    ∀ L : ℝ, ∀ pl : 0 < L, ∀ ε > 0, ∀ η > 0, ∃ δ > 0, ∀ k ∈ Icc (-δ) δ, k ≠ 0 →
      RadialPulse w L ρ σ (L*T) ε η k (path pl (P (L*k))) := by
  obtain ⟨T,pT,P,h⟩ := Homology.pulses w pr ps
  refine ⟨T,pT,P,?_⟩
  intro L pl ε pε η pη
  obtain ⟨d,q,r⟩ := h _ (div_pos pε (pow_pos pl 3)) _ (div_pos pη (add_pos one_pos pl))
  refine ⟨d/L,div_pos q pl,?_⟩
  intro k hk n
  have u : L*k ∈ Icc (-d) d := by
    refine ⟨?_,(le_div_iff₀' pl).mp hk.2⟩
    have z := mul_le_mul_of_nonneg_left hk.1 pl.le
    rwa [mul_neg,← mul_div_assoc,mul_div_cancel_left₀ _ pl.ne'] at z
  have y := radial w pl (r _ u (mul_ne_zero pl.ne' n)) pη
  rwa [mul_div_cancel_left₀ _ pl.ne'] at y

theorem prescribed_radial (pr : 0 < ρ) (ps : 0 < σ) (pS : 0 < S) :
    ∃ L > (0:ℝ), ∃ P : ℝ → ℝ → Space ≃ₜ Space,
    ∀ ε > 0, ∀ η > 0, ∃ δ > 0, ∀ k ∈ Icc (-δ) δ, k ≠ 0 →
      RadialPulse w L ρ σ S ε η k (P k) := by
  obtain ⟨T,pT,P,h⟩ := radial_family w pr ps
  have pl := div_pos pS pT
  refine ⟨_,pl,fun k => path pl (P ((S/T)*k)),?_⟩
  simpa only [div_mul_cancel₀ S pT.ne'] using h _ pl

end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
