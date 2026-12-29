/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyUniform
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyCore

/-! # Eulerian states on the affine, stationary and transition regions -/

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

theorem Run.layer_eq (h : Run φ k I B P Z) (ht : t ∈ I) :
    EqOn (MHD.physical B P t) (Z t) (Drift.testing φ) := by
  intro y hy
  have e : spatialVelocity P t y = MHD.U Z t y := by
    have z := Drift.testing_sub _ hy
    rw [spatialVelocity,Function.comp_apply,h.velocity t ht,Homeomorph.apply_symm_apply,
      joined,ite_eq_right (not_le.mpr z.1),ite_eq_right (not_le.mpr z.2)]
  rw [MHD.physical,h.density t ht hy,e,h.magnetic t ht hy]
  exact MHD.pack_read _

def affine (k : ℝ) (B : Space → Space) (t : ℝ) : Profile MHD.Index :=
  fun y => MHD.pack ((a k t)⁻¹ ^ 3) (k • y) ((a k t)⁻¹ ^ 2 • B y)

theorem Run.affine_germ (h : Run φ k I B P Z) (d : Continuous φ) (ht : t ∈ I)
    (u : UniqueDiffWithinAt ℝ I t) (hx : 25/32 < φ x) (F : Space → Space) :
    (fun y => MHD.physical F P t (a k t • y)) =ᶠ[𝓝 x] affine k F t := by
  have g := h.slice _ ht
  filter_upwards [d.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  have b : Material.velocity P t y = k • y := by
    apply Drift.affine_rate g.regular ht u
    intro s hs
    rw [((h.slice _ hs).high _ hy).1,a,add_smul,one_smul,smul_smul,mul_comm k]
  rw [← (g.high _ hy).1,MHD.physical,g.high_density d hy,g.high_flux d hy,spatialVelocity,
    Function.comp_apply,Homeomorph.symm_apply_apply,b]
  rfl

theorem Run.still_germ (h : Run φ k I B P Z) (d : Continuous φ) (ht : t ∈ I)
    (u : UniqueDiffWithinAt ℝ I t) (hx : φ x < 7/32) (F : Space → Space) :
    MHD.physical F P t =ᶠ[𝓝 x] MHD.quiet F t := by
  have g := h.slice _ ht
  filter_upwards [d.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  have b : Material.velocity P t y = 0 := by
    apply Drift.affine_rate g.regular ht u
    intro s hs
    rw [((h.slice _ hs).low _ hy).1,smul_zero,add_zero]
  obtain ⟨p,m⟩ := g.low_fields d hy F
  have q : MHD.physical F P t (P t y) = MHD.quiet F t y := by
    rw [MHD.physical,p,m,spatialVelocity,Function.comp_apply,Homeomorph.symm_apply_apply,b]
    rfl
  rwa [(g.low _ hy).1] at q

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
