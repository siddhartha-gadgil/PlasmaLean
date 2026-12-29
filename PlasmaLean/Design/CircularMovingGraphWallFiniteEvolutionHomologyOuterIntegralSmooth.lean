/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterIntegralRate

/-! # Regularity of scalar observables on moving compact sets -/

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

namespace Outer

namespace Slip

open Outer.Affine

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {ν : Measure E} [IsFiniteMeasure ν] {K : Set E} {t : ℝ}
    {Y : ℝ → E → ℝ}
variable {d : ℝ × Space}


theorem higher {n : ℕ} {f g : ℝ → ℝ} (d : ∀ᶠ s in 𝓝 t, HasDerivAt f (g s) s)
    (h : ContDiffAt ℝ n g t) : ContDiffAt ℝ (n+1) f t := by
  have l : ContDiffAt ℝ n (deriv f) t :=
    h.congr_of_eventuallyEq (d.mono fun _ i => i.deriv)
  obtain ⟨U,k,r⟩ := l.contDiffOn le_rfl (by simp)
  obtain ⟨V,a,o,b⟩ := _root_.mem_nhds_iff.mp (inter_mem k d)
  have c : ContDiffOn ℝ (n+1) f V := by
    rw [contDiffOn_succ_iff_deriv_of_isOpen o]
    exact ⟨fun _ hx => (show HasDerivAt f _ _ from (a hx).2).differentiableAt.differentiableWithinAt,
      by simp,r.mono (a.trans inter_subset_left)⟩
  exact c.contDiffAt (o.mem_nhds b)

theorem integrated (k : IsCompact K) (v : ∀ᵐ x ∂ν, x ∈ K)
    (h : ∀ x ∈ K, ContDiffAt ℝ 1 (Function.uncurry Y) (t,x)) :
    ContDiffAt ℝ 1 (fun s => ∫ x, Y s x ∂ν) t := by
  let g := fun s => ∫ x, dt Y s x ∂ν
  have a : ∀ᶠ s in 𝓝 t, HasDerivAt (fun y => ∫ x, Y y x ∂ν) (g s) s ∧ ContinuousAt g s :=
    (nearby k h).mono fun _ f => parametric k v f
  apply higher (n:=0) (a.mono fun _ i => i.1)
  apply contDiffAt_zero.mpr
  exact ⟨_,a,fun _ i => i.2.continuousWithinAt⟩

theorem cell_rate {L : ℝ → Plane → ℝ}
    (h : ∀ y, ContDiffAt ℝ 1 (Function.uncurry L) (t,y)) :
    ContDiffAt ℝ 1 (fun s => ∫ y, L s y ∂cellMeasure) t := by
  let K := Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π)
  have i : ∀ᵐ y ∂cellMeasure, y ∈ K := by
    rw [cellMeasure,Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with x hx
    exact ⟨Ioc_subset_Icc_self hx.1,Ioc_subset_Icc_self hx.2⟩
  exact integrated (isCompact_Icc.prod isCompact_Icc) i (fun _ _ => h _)

end Slip

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
