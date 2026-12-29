/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorMHDDivTransport

/-! # Preservation of the local magnetic divergence constraint -/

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

namespace Interior.Solenoidal

variable {X Y : ℝ × Space → Space} {t α : ℝ} {x : Space} {z : ℝ × Space}

variable {Ω K : Set Space} {I : Set ℝ} {U G : ℝ → Space → Space}
    {P : ℝ → Space ≃ₜ Space}

variable (c : ∀ s ∈ I, ∀ y ∈ Ω, ContDiffAt ℝ 2 (Function.uncurry U) (s,y))
    (d : ∀ s ∈ I, ∀ y ∈ Ω, ContDiffAt ℝ 2 (Function.uncurry G) (s,y))
    (h : ∀ s ∈ I, ∀ y ∈ Ω, advect U G s y =
      fderiv ℝ (U s) y (G s y) - fieldDiv (U s) y • G s y)
    (p : Patch Ω K P I) (f : Follows Ω I P U)
include c d h p f

theorem defect_constant (ht : t ∈ I) (hx : x ∈ Ω) :
    HasDerivAt (fun s => J P s x * divergence (Function.uncurry G) (s,P s x)) 0 t := by
  have v := rate_R p.regular t x
  rw [f t ht x hx] at v
  have m := p.mem ht hx
  have a := ((ddiv (d _ ht _ m)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
    (l := divergence (Function.uncurry G)) ((hasDerivAt_id' t).prodMk v))
  rw [defect p.op m (c _ ht) (d _ ht) (h _ ht)] at a
  have b := (f.jac_rate p ht hx).mul a
  change HasDerivAt (fun s => J P s x * divergence (Function.uncurry G) (s,P s x))
    (J P t x * fieldDiv (U t) (P t x) * divergence (Function.uncurry G) (t,P t x) +
      J P t x * (-divergence (Function.uncurry G) (t,P t x) * fieldDiv (U t) (P t x))) t at b
  convert b using 1
  ring

/-- Exact interior propagation of the constraint, independently of
the launch field or its extension elsewhere. -/
theorem propagate (k : Convex ℝ I) (h0 : 0 ∈ I)
    (zero : ∀ y ∈ Ω, fieldDiv (G 0) y = 0) (ht : t ∈ I) (hx : x ∈ Ω) :
    fieldDiv (G t) x = 0 := by
  let y := (P t).symm x
  have m : y ∈ Ω := p.mem_symm ht hx
  have j := equal_of_stationary
    (z := fun s => J P s y * divergence (Function.uncurry G) (s,P s y)) k ht h0
    (fun s hs => defect_constant c d h p f hs m)
  rw [show P t y = x from (P t).apply_symm_apply _,p.start,Homeomorph.refl_apply,id_eq,
    divergence_eq ((d _ ht _ hx).differentiableAt (by norm_num)),
    divergence_eq ((d _ h0 _ m).differentiableAt (by norm_num))] at j
  change J P t y * fieldDiv (G t) x =
    J P 0 y * fieldDiv (G 0) y at j
  rw [zero y m,mul_zero] at j
  exact (mul_eq_zero.mp j).resolve_left (p.positive ht y).ne'

end Interior.Solenoidal

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
