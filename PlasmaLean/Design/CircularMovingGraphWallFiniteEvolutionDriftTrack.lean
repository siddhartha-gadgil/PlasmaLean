/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftData
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDensity

/-! # Particle paths crossing an open transition layer -/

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

namespace Drift
open Interior

variable {Ω D E : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B : Space → Space} {x : Space}
    {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space}

/-- A locally prescribed Eulerian velocity, with no condition on trajectories
that are outside the layer. In particular the layer need not be invariant. -/
structure Track (Ω : Set Space) (P : ℝ → Space ≃ₜ Space) (I : Set ℝ)
    (U : ℝ → Space → Space) : Prop where
  op : IsOpen Ω
  regular : Regular P
  start : P 0 = Homeomorph.refl _
  positive : ∀ t ∈ I, ∀ x, 0 < J P t x
  spatial : ∀ t ∈ I, EqOn (spatialVelocity P t) (U t) Ω

namespace Track

variable (h : Track Ω P I U) (ht : t ∈ I) (hx : P t x ∈ Ω)
include h ht hx

theorem follows : Material.velocity P t x = U t (P t x) := by
  simpa only [spatialVelocity, Function.comp_apply, Homeomorph.symm_apply_apply] using h.spatial t ht hx

theorem path_rate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : ℝ → Space → E} (a : DifferentiableAt ℝ (Function.uncurry Z) (t,P t x)) :
    HasDerivAt (fun s => Z s (P s x)) (Interior.advect U Z t (P t x)) t := by
  have v := rate_R h.regular t x
  rw [h.follows ht hx] at v
  exact a.hasFDerivAt.comp_hasDerivAt t (l := Function.uncurry Z)
    ((hasDerivAt_id' t).prodMk v)

theorem jac_rate :
    HasDerivAt (fun s => J P s x) (J P t x * fieldDiv (U t) (P t x)) t := by
  have e := (h.spatial t ht).eventuallyEq_of_mem (h.op.mem_nhds hx)
  have r := rate_J h.regular t x
  rw [Jdot_div h.regular (h.positive t ht x), fieldDiv, e.fderiv_eq] at r
  exact r

variable (s : System Ω I B μ p ρ γ N U G)
include s

theorem density_path :
    HasDerivAt (fun r => J P r x * N r (P r x)) 0 t := by
  have d := h.path_rate ht hx (s.dn t ht _ hx)
  rw [s.mass t ht _ hx] at d
  have r := (h.jac_rate ht hx).mul d
  rw [show J P t x * fieldDiv (U t) (P t x) * N t (P t x) +
      J P t x * (-N t (P t x) * fieldDiv (U t) (P t x)) = 0 by ring] at r
  exact r

theorem gradient_rate :
    Fdot P t x = (fderiv ℝ (U t) (P t x)).comp (F P t x) := by
  have c : DifferentiableAt ℝ (U t) (P t x) :=
    (s.du t ht _ hx).comp _ ((differentiableAt_const t).prodMk differentiableAt_id)
  have p : ContDiff ℝ 2 (P t) := h.regular.comp (contDiff_const.prodMk contDiff_id)
  have e : Material.velocity P t =ᶠ[𝓝 x] U t ∘ P t := by
    filter_upwards [(P t).continuous.continuousAt (h.op.mem_nhds hx)] with y hy
    exact h.follows ht hy
  rw [Fdot_eq h.regular,e.fderiv_eq,fderiv_comp _ c (p.differentiable (by norm_num) x)]
  rfl

theorem flux_rate :
    HasDerivAt (fun r => J P r x • G r (P r x))
      (fderiv ℝ (U t) (P t x) (J P t x • G t (P t x))) t := by
  have d := h.path_rate ht hx (s.dg t ht _ hx)
  rw [s.induction t ht _ hx] at d
  have e := (h.jac_rate ht hx).smul d
  rw [smul_sub,← mul_smul,sub_add_cancel] at e
  rw [map_smul]
  exact e

end Track

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
