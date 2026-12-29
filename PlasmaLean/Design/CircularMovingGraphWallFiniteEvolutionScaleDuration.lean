/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleCommon

/-! # Fixed reference densities and an arbitrarily long moving ideal solution -/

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

open Stress

variable {τ b : ℝ} (w : Device τ b) {ρ σ γ ε η a S T L e t s : ℝ} (pl : 0 < L)
    {P : ℝ → Space ≃ₜ Space}

/-- All readings in the actual enlarged space. In particular ε
bounds the total kinetic functional, without dividing by volume. -/
def Pulse (L ρ σ γ S ε η a : ℝ) (P : ℝ → Space ≃ₜ Space) : Prop :=
  (∃ e > (0:ℝ), Travelling w L ρ σ γ S e ε a P) ∧
  Drift.OpenRegular (Dilation.back L ⁻¹' core w.v.R w.v.z)
    (Dilation.back L ⁻¹' core w.v.S w.v.w)
    (w.v.F ∘ Dilation.back L) (w.v.G ∘ Dilation.back L) P (Icc 0 S) ∧
  Paired (Dilation.back L ⁻¹' core w.v.R w.v.z) (w.v.G ∘ Dilation.back L)
    P (Icc 0 S) L η ∧
  ∃ s ∈ Ioc 0 S, ∃ k > (0:ℝ), Drift.OppositeRates P
    (Dilation.back L ⁻¹' (core w.v.S w.v.w \ closure (core w.v.R w.v.z))) s k

/-- The time per unit length is independent of both tolerances.
The speed threshold can depend on the size of the device. -/
theorem length_family (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ) :
    ∃ T > (0:ℝ), ∃ P : ℝ → ℝ → Space ≃ₜ Space,
    ∀ L : ℝ, ∀ pl : 0 < L, ∀ ε > 0, ∀ η > 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      Pulse w L ρ σ γ (L*T) ε η a (path pl (P a)) := by
  obtain ⟨T,pT,R,pR,P,h⟩ := smooth_interval w pr ps pg
  refine ⟨T,pT,P,?_⟩
  intro L pl ε pε η pη
  filter_upwards [h _ (div_pos pε (pow_pos pl 3)) _ pη] with a g
  obtain ⟨p,f,o,z,s,m,r⟩ := g
  have n := norm_pos_iff.mpr (Drift.rise_ne f.speed.ne')
  exact ⟨⟨_,mul_pos (pow_pos pl 3) p,travel w pl f⟩,regular_pulse pl o,
    paired pl (pulse_time pl _) z,L*s,⟨mul_pos pl m.1,mul_le_mul_of_nonneg_left m.2 pl.le⟩,
    _,div_pos (div_pos n (mul_pos (by norm_num) pR)) pl,opposite pl r⟩

theorem prescribed (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ) (pS : 0 < S) :
    ∃ L > (0:ℝ), ∃ P : ℝ → ℝ → Space ≃ₜ Space,
      ∀ ε > 0, ∀ η > 0, ∀ᶠ a : ℝ in 𝓝[>] 0, Pulse w L ρ σ γ S ε η a (P a) := by
  obtain ⟨T,pT,P,h⟩ := length_family w pr ps pg
  have pl := div_pos pS pT
  refine ⟨_,pl,fun a => path pl (P a),?_⟩
  simpa only [div_mul_cancel₀ S pT.ne'] using h _ pl

end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
