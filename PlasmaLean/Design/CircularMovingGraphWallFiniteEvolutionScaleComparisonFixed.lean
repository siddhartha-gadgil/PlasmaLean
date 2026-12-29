/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonBounds

/-! # Reading the moving state at a fixed physical point -/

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

variable {τ b : ℝ} (w : Device τ b) {ρ σ ε η k L T t s : ℝ} (pl : 0 < L)
    {P : ℝ → Space ≃ₜ Space} {K : Set Space} {x : Space}

variable {w} {D : Set Space} {C δ r : ℝ}

def field (w : Device τ b) (L : ℝ) (P : ℝ → Space ≃ₜ Space) (t : ℝ) :=
  pushField (P t) (w.v.F ∘ Dilation.back L)

theorem fixed_point (h : RadialPulse w L ρ σ T ε η (k/L) P) (ht : t ∈ Icc 0 T)
    (rdef : r = Homology.a (k/L) t) (v : (r,Dilation.back L x) ∈ valid w) :
    x ∈ P t '' (Dilation.back L ⁻¹' core w.v.R w.v.z) ∧
    field w L P t x = profile w (r,Dilation.back L x) ∧
    L * (512696.52288 - pressure P t x) = 512696.52288 * coefficient r * k * t := by
  classical
  have b : Dilation.back L (r⁻¹ • x) = r⁻¹ • Dilation.back L x := smul_comm _ _ _
  have j : r⁻¹ • x ∈ Dilation.back L ⁻¹' core w.v.R w.v.z := by
    rw [mem_preimage,b]
    exact v.2
  have p : 0 < r := lt_of_lt_of_le (by norm_num) v.1.1
  obtain ⟨a,_,f⟩ := h.dilation t ht _ (subset_closure j)
  rw [← rdef,smul_inv_smul₀ p.ne'] at a
  have e : w.v.field w.H (r⁻¹ • Dilation.back L x) = w.v.F (r⁻¹ • Dilation.back L x) :=
    piecewise_eq_of_mem _ _ _ v.2
  have q := discrepancy w h ht j
  rw [a,← rdef] at q
  rw [a,← rdef,b] at f
  refine ⟨⟨_,j,a⟩,?_,q⟩
  simp only [field,profile,e,f]

end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
