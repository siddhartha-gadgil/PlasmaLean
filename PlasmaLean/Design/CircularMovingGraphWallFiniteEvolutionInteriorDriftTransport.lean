/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDriftEdges

/-! # Local solenoidal propagation with an auxiliary transport velocity -/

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

variable {Ω K : Set Space} {I : Set ℝ} {U G X : ℝ → Space → Space}
    {P : ℝ → Space ≃ₜ Space} {t : ℝ} {x : Space}

theorem spatial_zero {Q : ℝ × Space → ℝ} (r : DifferentiableAt ℝ Q (t,x))
    (e : (fun y => Q (t,y)) =ᶠ[𝓝 x] fun _ => 0) (w : Space) :
    fderiv ℝ Q (t,x) (0,w) = 0 := by
  have g := e.fderiv_eq (𝕜 := ℝ)
  erw [(slice r).fderiv,fderiv_const] at g
  exact congrArg (fun D : Space →L[ℝ] ℝ => D w) g

/-- We can replace the velocity on an open collar where magnetic
divergence vanishes. This needs a spatial neighborhood at this time,
without any condition on the extension outside the layer. -/
theorem replace_velocity (o : IsOpen Ω) (hx : x ∈ Ω)
    (c : ∀ y ∈ Ω, ContDiffAt ℝ 2 (Function.uncurry U) (t,y))
    (d : ∀ y ∈ Ω, ContDiffAt ℝ 2 (Function.uncurry G) (t,y))
    (h : ∀ y ∈ Ω, advect U G t y = fderiv ℝ (U t) y (G t y) - fieldDiv (U t) y • G t y)
    (m : (X t =ᶠ[𝓝 x] U t) ∨ (∀ᶠ y in 𝓝 x, fieldDiv (G t) y = 0)) :
    fderiv ℝ (divergence (Function.uncurry G)) (t,x) (1,X t x) =
      -divergence (Function.uncurry G) (t,x) * fieldDiv (X t) x := by
  have a := defect o hx c d h
  rcases m with b | b
  · have y : fieldDiv (X t) x = fieldDiv (U t) x := by rw [fieldDiv,b.fderiv_eq]; rfl
    rw [b.eq_of_nhds,y]
    exact a
  have e : (fun y => divergence (Function.uncurry G) (t,y)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [o.mem_nhds hx,b] with y hy by'
    rw [divergence_eq ((d y hy).differentiableAt (by norm_num))]
    exact by'
  have f := spatial_zero (ddiv (d x hx)).differentiableAt e (X t x - U t x)
  have j : divergence (Function.uncurry G) (t,x) = 0 := e.eq_of_nhds
  rw [show ((1,X t x) : ℝ × Space) = (1,U t x) + (0,X t x - U t x) by simp,
    map_add,a,f,j]
  ring

variable (c : ∀ s ∈ I, ∀ y ∈ Ω, ContDiffAt ℝ 2 (Function.uncurry G) (s,y))
    (h : ∀ s ∈ I, ∀ y ∈ Ω, fderiv ℝ (divergence (Function.uncurry G)) (s,y) (1,X s y) =
      -divergence (Function.uncurry G) (s,y) * fieldDiv (X s) y)
    (p : Patch Ω K P I) (f : Follows Ω I P X)
include c h p f

theorem auxiliary_constant (ht : t ∈ I) (hx : x ∈ Ω) :
    HasDerivAt (fun s => J P s x * divergence (Function.uncurry G) (s,P s x)) 0 t := by
  have v := rate_R p.regular t x
  rw [f t ht x hx] at v
  have m := p.mem ht hx
  have a := ((ddiv (c _ ht _ m)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
    (l := divergence (Function.uncurry G)) ((hasDerivAt_id' t).prodMk v))
  rw [h t ht _ m] at a
  have b := (f.jac_rate p ht hx).mul a
  change HasDerivAt (fun s => J P s x * divergence (Function.uncurry G) (s,P s x))
    (J P t x * fieldDiv (X t) (P t x) * divergence (Function.uncurry G) (t,P t x) +
      J P t x * (-divergence (Function.uncurry G) (t,P t x) * fieldDiv (X t) (P t x))) t at b
  convert b using 1
  ring

/-- Exact propagation of the constraint by an auxiliary field. -/
theorem auxiliary_propagate (k : Convex ℝ I) (h0 : 0 ∈ I)
    (zero : ∀ y ∈ Ω, fieldDiv (G 0) y = 0) (ht : t ∈ I) (hx : x ∈ Ω) :
    fieldDiv (G t) x = 0 := by
  let y := (P t).symm x
  have m : y ∈ Ω := p.mem_symm ht hx
  have j := equal_of_stationary
    (z := fun s => J P s y * divergence (Function.uncurry G) (s,P s y)) k ht h0
    (fun s hs => auxiliary_constant c h p f hs m)
  rw [show P t y = x from (P t).apply_symm_apply _,p.start,Homeomorph.refl_apply,id_eq,
    divergence_eq ((c _ ht _ hx).differentiableAt (by norm_num)),
    divergence_eq ((c _ h0 _ m).differentiableAt (by norm_num))] at j
  change J P t y * fieldDiv (G t) x =
    J P 0 y * fieldDiv (G 0) y at j
  rw [zero y m,mul_zero] at j
  exact (mul_eq_zero.mp j).resolve_left (p.positive ht y).ne'

end Interior.Solenoidal

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
