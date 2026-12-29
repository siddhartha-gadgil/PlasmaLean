/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorHomologyJetGerm

/-! # Fourth-order regularity on the two open moving cells -/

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

variable {D E W : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {t k T τ L ε : ℝ} {B F : Space → Space} {x : Space} {φ : Space → ℝ}
    {Z : ℝ → Profile MHD.Index}

theorem affine_regular (k t : ℝ) (f : ContDiffAt ℝ 4 F x) :
    ContDiffAt ℝ 4 (affine k F t) x := by
  apply contDiffAt_pi.mpr
  rintro (_|i|i)
  · exact contDiffAt_const
  · have y : ContDiffAt ℝ 4 (fun v : Space => k • v) x := by fun_prop
    exact (contDiffAt_piLp 2).mp y i
  have y : ContDiffAt ℝ 4 (fun v => (a k t)⁻¹ ^ 2 • F v) x := by fun_prop
  exact (contDiffAt_piLp 2).mp y i

theorem Run.at_affine (h : Run φ k I B P Z) (d : Continuous φ) (ht : t ∈ I)
    (u : UniqueDiffWithinAt ℝ I t) (hx : 25/32 < φ x) (f : ContDiffAt ℝ 4 F x) :
    ContDiffAt ℝ 4 (MHD.physical F P t) (P t x) := by
  have p := h.slice _ ht
  have b : ContDiffAt ℝ 4 (fun y => MHD.physical F P t (a k t • y)) ((a k t)⁻¹ • (a k t • x)) := by
    rw [inv_smul_smul₀ p.scale.ne']
    exact (affine_regular k t f).congr_of_eventuallyEq (h.affine_germ d ht u hx F)
  have j := b.comp (f := fun y => (a k t)⁻¹ • y) (a k t • x)
    (by fun_prop)
  rw [(p.high _ hx).1]
  simpa [Function.comp_def,smul_inv_smul₀ p.scale.ne'] using j

/-- The change of volume does not prevent spatial smoothness within
either moving cell. The statement concerns the two separate fields
and requires no smooth extension through a sheet. -/
theorem Run.regular (h : Run φ k (Icc 0 τ) B P Z)
    (d : Drift.Cut φ D E) (p : 0 < τ) (od : IsOpen D) (oe : IsOpen E)
    (f : Side D F) (g : Side (E \ closure D) B)
    (z : ∀ t ∈ Icc 0 τ, ContDiff ℝ 4 (Z t)) :
    Drift.OpenRegular D E F B P (Icc 0 τ) := by
  have j := uniqueDiffOn_Icc p
  constructor
  · rintro t ht _ ⟨x,hx,rfl⟩
    have e : 25/32 < φ x := by rw [d.core (subset_closure hx)]; norm_num
    exact h.at_affine d.smooth.continuous ht (j _ ht) e
      (MHD.side_analytic od f hx).contDiffAt
  rintro t ht _ ⟨x,hx,rfl⟩
  have r := h.slice _ ht
  have b : ContDiffAt ℝ 4 B x := (MHD.side_analytic (oe.sdiff isClosed_closure) g hx).contDiffAt
  by_cases n : x ∈ Drift.transition φ
  · have m := r.image_transition (mem_image_of_mem _ n)
    exact (z _ ht).contDiffAt.congr_of_eventuallyEq
      ((h.layer_eq ht).eventuallyEq_of_mem (d.testing_open.mem_nhds m))
  by_cases l : φ x < 7/32
  · rw [(r.low _ l).1]
    have y : ContDiffAt ℝ 4 (MHD.quiet B t) x := MHD.launch_regular contDiffAt_const b
    exact y.congr_of_eventuallyEq (h.still_germ d.smooth.continuous ht (j _ ht) l B)
  exact h.at_affine d.smooth.continuous ht (j _ ht)
    (lt_of_not_ge (fun m => n ⟨le_of_not_gt l,m⟩)) b

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
