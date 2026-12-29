/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorForce

/-! # A local classical sufficient condition for full momentum balance -/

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

variable {G : Space → Space} {Q : Space → ℝ}

/-- The conservative pressure and magnetic force at a single time slice.
The field G and gas pressure Q are in current spatial coordinates. -/
structure ForceLaw (Ω : Set Space) (B : Space → Space) (P : ℝ → Space ≃ₜ Space)
    (μ p ρ γ t : ℝ) (G : Space → Space) (Q : Space → ℝ) : Prop where
  magnetic : EqOn G (pushField (P t) B) Ω
  pressure : EqOn Q (fun y => μ*p*(density (P t) y)^γ) Ω
  smooth : ContDiffOn ℝ 1 G Ω
  thermal : ContDiffOn ℝ 1 Q Ω
  solenoidal : ∀ y ∈ Ω, fieldDiv G y = 0
  force_eq : ∀ y ∈ Ω, force G Q y = (μ*ρ*density (P t) y) • spatialAcceleration P t y

theorem ForceLaw.div (h : ForceLaw Ω B P μ p ρ γ t G Q) (o : IsOpen Ω)
    (v : ContDiff ℝ 1 V) :
    EqOn (fieldDiv (traction V G Q)) (spatialWork B P μ p ρ γ t V) Ω := by
  intro x hx
  have g := (h.smooth.contDiffAt (o.mem_nhds hx)).differentiableAt one_ne_zero
  have q := (h.thermal.contDiffAt (o.mem_nhds hx)).differentiableAt one_ne_zero
  rw [div_traction (v.differentiable one_ne_zero x) g q (h.solenoidal _ hx),
    h.force_eq _ hx,real_inner_smul_right,spatialWork]
  simp only [first,total,h.magnetic hx,h.pressure hx]

theorem ForceLaw.balance (h : ForceLaw Ω B P μ p ρ γ t G Q)
    (o : IsOpen Ω) (cp : IsCompact (closure Ω)) : Balance Ω B P μ p ρ γ t := by
  intro V v k l
  obtain ⟨c,s⟩ := traction_smooth o v l h.smooth h.thermal
  have m : HasCompactSupport (traction V G Q) :=
    k.isCompact.of_isClosed_subset (isClosed_tsupport _) s
  rw [← setIntegral_congr_fun o.measurableSet (h.div o v)]
  exact Rest.zero_div cp o.measurableSet c m
    (fun _ hy => image_eq_zero_of_notMem_tsupport (fun b => hy (l (s b))))

theorem Patch.cell (h : Patch Ω K P I) (inc : Ω ⊆ D) (cp : IsCompact (closure D))
    (f : ∀ t ∈ I, ∃ G Q, ForceLaw Ω B P μ p ρ γ t G Q) : Cell D B P μ p ρ γ I := by
  refine ⟨Ω,K,inc,h,?_⟩
  intro t ht
  obtain ⟨_,_,a⟩ := f t ht
  exact a.balance h.op (cp.of_isClosed_subset isClosed_closure (closure_mono inc))

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
