/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonSides

/-! # Control of the set of labels crossing the inner interface -/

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

variable {x y : Space} {R : ℝ}

theorem keeps_side (p : 0 < L)
    (f : y ∉ cthickening R (frontier (Dilation.back L ⁻¹' D)))
    (b : L * dist (Dilation.back L y) x ≤ R) :
    x ∈ D ↔ Dilation.back L y ∈ D := by
  have q : dist y (L • x) ≤ R := by
    rw [dist_eq_norm] at b ⊢
    rw [← norm_smul_of_nonneg p.le,smul_sub,Dilation.back,smul_inv_smul₀ p.ne'] at b
    exact b
  have s := Cuts.side f q
  simpa only [mem_preimage,Dilation.back,inv_smul_smul₀ p.ne'] using s

theorem time_bound (p : 0 < L) (c : 0 ≤ C) (ht : t ∈ Icc (0:ℝ) 10) :
    C * |L⁻¹ * t| ≤ C * 10 / L := by
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr p.le) ht.1),div_eq_mul_inv,
    mul_right_comm C 10,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht.2
    (inv_nonneg.mpr p.le)) c

theorem Both.away (h : Both w P (L⁻¹*t) C) (p : 0 < L) (c : 0 ≤ C)
    (ht : t ∈ Icc (0:ℝ) 10) (d : EqOn (P (L⁻¹*t)) id (Plasma w)ᶜ)
    (r : C*10 ≤ R) (f : y ∉ cthickening R (frontier (Dilation.back L ⁻¹' Inner w))) :
    ‖variation w (P (L⁻¹*t)) (Dilation.back L y)‖ ≤ C * 10 / L := by
  by_cases m : Dilation.back L y ∈ Plasma w
  · have i := source_mem d m
    have q := (h.speed _ i).trans (time_bound p c ht)
    rw [Homeomorph.apply_symm_apply,le_div_iff₀ p,mul_comm] at q
    have e := keeps_side p f (q.trans r)
    apply le_trans _ (time_bound p c ht)
    simpa only [Homeomorph.apply_symm_apply] using
      h.same i (by rw [Homeomorph.apply_symm_apply]; exact m)
        (by rw [Homeomorph.apply_symm_apply]; exact e)
  rw [variation,indicator_of_notMem m,norm_zero]
  positivity

end Bulk
end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
