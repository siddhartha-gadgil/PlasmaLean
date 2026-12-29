/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterTraction

/-! # Material virtual work against a test with variable cutoff -/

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

namespace Affine

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d e : ℝ × Space} {c : Space}


theorem contract_product (S A : Space →L[ℝ] Space) (z : Space)
    (r : ℝ) (f : Space →L[ℝ] ℝ) :
    contract S (r • A + f.smulRight z) = r * contract S A + f (S.adjoint z) := by
  have g : S.adjoint.comp (f.smulRight z) = f.smulRight (S.adjoint z) := by
    ext1 x
    simp [ContinuousLinearMap.smulRight_apply]
  rw [Material.contract,Material.contract,ContinuousLinearMap.comp_add,ContinuousLinearMap.comp_smul,
    g,map_add,map_smul,smul_eq_mul]
  congr 1
  rw [TauCeti.traceCLM_apply]
  exact LinearMap.trace_smulRight f.toLinearMap _

def surfaceVector (B : Space → Space) (R : ℝ → Space ≃ₜ Space) (μ p γ t : ℝ)
    (X : Space → Space) (x : Space) :=
  (piolaAt B R μ p γ t x).adjoint (X x)

theorem product (l : ContDiff ℝ 1 φ) (c : ContDiff ℝ 1 X) (h : ContDiff ℝ 1 V)
    (e : V x = surfaceVector B R μ p γ t X x) (ρ : ℝ) :
    piolaWork B R μ p ρ γ t (φ • X) x =
      fieldDiv (φ • V) x + φ x * (piolaWork B R μ p ρ γ t X x - fieldDiv V x) := by
  have i : fieldDiv (φ • V) x = fderiv ℝ φ x (V x) + φ x * fieldDiv V x :=
    fieldDiv_smul (l.differentiable one_ne_zero x) (h.differentiable one_ne_zero x)
  rw [piolaWork,fderiv_smul (l.differentiable one_ne_zero x) (c.differentiable one_ne_zero x),
    contract_product,Pi.smul_apply',real_inner_smul_left,i,e,surfaceVector,piolaWork]
  ring

theorem surface_smooth (j : 0 < Material.J R t x) (g : Regular R)
    (b : ContDiffAt ℝ 1 B x) (c : ContDiff ℝ 1 X) (μ p γ : ℝ) :
    ContDiffAt ℝ 1 (surfaceVector B R μ p γ t X) x := by
  have i : ContDiff ℝ 1 (Material.J R t) := (smooth_J g).comp (contDiff_const.prodMk contDiff_id)
  have f : ContDiff ℝ 1 (Material.F R t) := (smooth_F g).comp (contDiff_const.prodMk contDiff_id)
  have m : ContDiffAt ℝ 1 (fun x => (Material.F R t x).inverse) x :=
    ((invertible j).contDiffAt_map_inverse (n:=1)).comp x f.contDiffAt
  let Y := fun y => (Material.J R t y)⁻¹ • Material.F R t y (B y)
  let P := fun y => μ*p*(Material.J R t y)^(-γ)
  have d : ContDiffAt ℝ 1 Y x :=
    (i.contDiffAt.inv j.ne').smul (f.contDiffAt.clm_apply b)
  have a : ContDiffAt ℝ 1 P x :=
    contDiffAt_const.mul (i.contDiffAt.rpow_const_of_ne j.ne')
  have k : ContDiffAt ℝ 1 (fun y => cauchy (Y y) (P y) (X y)) x := by
    simp only [cauchy_apply]
    exact ((d.inner ℝ c.contDiffAt).smul d).sub
      ((((d.norm_sq ℝ).div_const _).add a).smul c.contDiffAt)
  apply (i.contDiffAt.smul (m.clm_apply k)).congr_of_eventuallyEq
  filter_upwards [i.continuous.continuousAt.eventually (lt_mem_nhds j)] with y hy
  simp only [surfaceVector,piolaAt,piola,stress_image hy,map_smulₛₗ,starRingEnd_apply,
    star_trivial,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,cauchy_symm]
  rfl

end Affine

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
