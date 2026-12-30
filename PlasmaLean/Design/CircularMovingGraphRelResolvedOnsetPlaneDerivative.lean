/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetPlaneFlat

/-! # Derivatives of weighted stress tensors at vacuum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

namespace Onset

open InnerProductSpace

variable {w : ℝ} {x z e : Space} {O : Set Space}

namespace Plane
open Asymptotics

variable {κ : Space → ℝ} {A : Space → Space} {H : ℝ → ℝ} {C η δ : ℝ}


theorem derivative (k : ContDiff ℝ 1 κ) (n : ∀ x, 0 ≤ κ x)
    (a : ContDiff ℝ 1 A) (f : κ x < η)
    (b : ∀ᶠ z in 𝓝 x, ‖A z‖ ≤ C * κ z)
    (v : ContinuousOn H (Icc 0 η)) (s : ∀ t ∈ Ioc 0 η, ContDiffAt ℝ 1 H t) :
    HasFDerivAt (fun z => H (κ z) • A z)
      (H (κ x) • fderiv ℝ A x +
        (deriv H (κ x) • fderiv ℝ κ x).smulRight (A x)) x := by
  rcases (n x).eq_or_lt with u|u
  · obtain ⟨r,g⟩ := flat k n u.symm b
    convert flat_weighted k n u.symm b (comp_continuous k n f v) using 1
    ext
    simp [r,g.fderiv]
  have d := (s _ ⟨u,f.le⟩).differentiableAt one_ne_zero
  exact (d.hasDerivAt.comp_hasFDerivAt x (k.differentiable one_ne_zero x).hasFDerivAt).smul
    (a.differentiable one_ne_zero x).hasFDerivAt

theorem tiny {h : ℝ → ℝ} (p : 0 < η)
    (v : ContinuousOn h (Icc 0 η)) (u : ∀ t ∈ Ioc 0 η, 0 < h t)
    (l : Tendsto (fun t => t * deriv H t / h t) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => t * deriv H t) (𝓝[>] 0) (𝓝 0) := by
  have j : Tendsto h (𝓝[>] 0) (𝓝 (h 0)) := by
    apply (v _ ⟨le_rfl,p.le⟩).tendsto.mono_left
    exact le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT p) Ioc_subset_Icc_self))
  have q := l.mul j
  rw [zero_mul] at q
  refine q.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT p] with t ht
  exact div_mul_cancel₀ _ (u t ht).ne'

end Plane

end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
