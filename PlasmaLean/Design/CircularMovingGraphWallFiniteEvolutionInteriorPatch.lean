/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionRest

/-! # Interior perturbations with a stationary collar -/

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

namespace Interior

variable {Ω K D : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B V : Space → Space} {x : Space}

/-- A material motion supported in a fixed compact subset K of an
open patch Ω. Only the motion in the specified time set is constrained. -/
structure Patch (Ω K : Set Space) (P : ℝ → Space ≃ₜ Space) (I : Set ℝ) : Prop where
  op : IsOpen Ω
  cp : IsCompact K
  sub : K ⊆ Ω
  regular : Regular P
  start : P 0 = Homeomorph.refl _
  fixed : ∀ s ∈ I, EqOn (P s) id Kᶜ
  jac : ∀ s ∈ I, ∀ x ∈ K, 0 < J P s x

/-- Interior momentum on a single open set. The test need not reach any
interface or the vessel boundary. -/
def Balance (Ω : Set Space) (B : Space → Space) (P : ℝ → Space ≃ₜ Space)
    (μ p ρ γ t : ℝ) :=
  ∀ V : Space → Space, ContDiff ℝ 1 V → HasCompactSupport V → tsupport V ⊆ Ω →
    (∫ y in Ω, spatialWork B P μ p ρ γ t V y) = 0

namespace Patch

variable (h : Patch Ω K P I) (ht : t ∈ I)
include h ht

theorem image (inc : K ⊆ D) : P t '' D = D := by
  have a : EqOn (P t) id Dᶜ := (h.fixed t ht).mono (compl_subset_compl.mpr inc)
  exact compl_injective (by rw [← image_compl_eq (P t).bijective,a.image_eq,image_id])

theorem outside (a : x ∉ K) : ⇑(P t) =ᶠ[𝓝 x] id := by
  filter_upwards [h.cp.isClosed.isOpen_compl.mem_nhds a] with y hy using h.fixed _ ht hy

theorem positive (x : Space) : 0 < J P t x := by
  by_cases a : x ∈ K
  · exact h.jac t ht x a
  rw [J,F,(h.outside ht a).fderiv_eq,fderiv_id]
  exact (show (ContinuousLinearMap.id ℝ Space).det = 1 from LinearMap.det_id).symm ▸ one_pos

theorem label_outside (a : x ∉ K) : (P t).symm x = x :=
  (P t).symm_apply_eq.mpr (h.fixed _ ht a).symm

theorem density_outside (a : x ∉ K) : density (P t) x = 1 := by
  rw [density,h.label_outside ht a,(h.outside ht a).fderiv_eq,fderiv_id]
  simp [ContinuousLinearMap.det]

theorem push_outside (a : x ∉ K) (B : Space → Space) : pushField (P t) B x = B x := by
  rw [pushField,h.label_outside ht a,(h.outside ht a).fderiv_eq,fderiv_id]
  simp [ContinuousLinearMap.det]

theorem velocity_outside (d : UniqueDiffWithinAt ℝ I t) (a : x ∉ K) :
    Material.velocity P t x = 0 := by
  have zero : HasDerivWithinAt (fun s => P s x) 0 I t :=
    (hasDerivWithinAt_const t I x).congr (fun s hs => h.fixed _ hs a) (h.fixed _ ht a)
  exact ((rate_R h.regular t x).hasDerivWithinAt.derivWithin d).symm.trans (zero.derivWithin d)

theorem acceleration_outside (d : UniqueDiffOn ℝ I) (a : x ∉ K) :
    spatialAcceleration P t x = 0 := by
  have zero : HasDerivWithinAt (fun s => Material.velocity P s x) 0 I t :=
    (hasDerivWithinAt_const t I (0:Space)).congr
      (fun s hs => h.velocity_outside hs (d _ hs) a) (h.velocity_outside ht (d _ ht) a)
  rw [spatialAcceleration,Function.comp_apply,h.label_outside ht a]
  exact ((rate_velocity h.regular t x).hasDerivWithinAt.derivWithin (d _ ht)).symm.trans
    (zero.derivWithin (d _ ht))

theorem work_outside (d : UniqueDiffOn ℝ I) (a : x ∉ K) (B V : Space → Space) (μ p ρ γ : ℝ) :
    spatialWork B P μ p ρ γ t V x = first V B (μ*p) x := by
  rw [spatialWork,h.density_outside ht a,h.acceleration_outside ht d a]
  simp [first,total,h.push_outside ht a]

end Patch

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
