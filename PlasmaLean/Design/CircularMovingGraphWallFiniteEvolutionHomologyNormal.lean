/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyShape

/-! # Material normal velocity at a support point of the physical sheet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

open Stress

variable {τ b : ℝ} (w : Device τ b) {ρ σ ε η k L T t s : ℝ} {φ : Space → ℝ}
    {P : ℝ → Space ≃ₜ Space}


def sheet (z : Plane) : Space := Forms.torusMap w.v.R w.v.z z

theorem sheet_mem (z : Plane) : sheet w z ∈ closure (core w.v.R w.v.z) :=
  frontier_subset_closure ((Faces.first w.wall).subset (mem_range_self z))

theorem sheet_smooth : ContDiff ℝ 2 (sheet w) := w.v.dom.inner.contDiff_torusMap

theorem normal (z : Plane) (m : IsMaxOn (fun y => ‖y‖) (closure (core w.v.R w.v.z)) (sheet w z))
    (v : Plane) : ⟪sheet w z, fderiv ℝ (sheet w) z v⟫ = 0 := by
  let f := innerSL ℝ (sheet w z)
  have j : IsMaxOn (f ∘ sheet w) univ z := by
    intro q _
    change ⟪sheet w z,sheet w q⟫ ≤ ⟪sheet w z,sheet w z⟫
    rw [real_inner_self_eq_norm_sq]
    have j : ‖sheet w q‖ ^ 2 ≤ ‖sheet w z‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (m (sheet_mem w q)) 2
    nlinarith only [j,norm_sub_sq_real (sheet w z) (sheet w q),
      sq_nonneg ‖sheet w z - sheet w q‖]
  have l := ((sheet_smooth w).differentiable (by norm_num) z).hasFDerivAt
  have r := (j.isLocalMax univ_mem).hasFDerivAt_eq_zero (f.hasFDerivAt.comp z l)
  exact congrArg (fun L : Plane →L[ℝ] ℝ => L v) r

variable {w}

theorem Pulse.velocity (h : Pulse w ρ σ T ε η k P) (pt : 0 < T)
    (ht : t ∈ Icc 0 T) (z : Plane) :
    Material.velocity P t (sheet w z) = k • sheet w z := by
  have f (s) (hs : s ∈ Icc 0 T) := (h.radial_map hs).map _ (sheet_mem w z)
  have d : HasDerivAt (fun s => a k s • sheet w z) (k • sheet w z) t :=
    (a_rate k t).smul_const _
  have l := d.hasDerivWithinAt (s:=Icc 0 T) |>.congr f (f t ht)
  have j := uniqueDiffOn_Icc pt t ht
  have y : Regular P := h.solution.motion.inner
  exact ((rate_R y t _).hasDerivWithinAt.derivWithin j).symm.trans (l.derivWithin j)

theorem Pulse.tangent (h : Pulse w ρ σ T ε η k P) (ht : t ∈ Icc 0 T)
    (z v : Plane) : fderiv ℝ (P t ∘ sheet w) z v = a k t • fderiv ℝ (sheet w) z v := by
  have r : P t ∘ sheet w = a k t • sheet w := funext fun y =>
    (h.radial_map ht).map _ (sheet_mem w y)
  have q := ((sheet_smooth w).differentiable (by norm_num) z).hasFDerivAt
  rw [r,(q.const_smul (a k t)).fderiv]
  rfl

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
