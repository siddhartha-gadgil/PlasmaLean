/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchGalerkinFields

/-! # The finite-dimensional stress as a function of time and displacement -/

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

namespace LaunchTest

open Outer.Affine Outer.Slip

namespace Galerkin

open Quadratic

variable {ι : Type} [Fintype ι] {D : Set Space}
    {Y W : ι → Space → Space} {F : Space → Space} {x : Space} {t : ℝ}
variable {B X : Space → Space} {S : ℝ → Space ≃ₜ Space}
    {μ σ q γ : ℝ} {K Ω : Set Space}


/-- Material stress, for arbitrary gas exponent and pressure. -/
def tensor (γ p : ℝ) (b : Space) (L : Matrix) :=
  piola L (Material.cauchy (L.det⁻¹ • L b) (p*L.det^(-γ)))

theorem tensor_eq (j : 0 < Material.J S t x) (B : Space → Space) (μ q γ : ℝ) :
    piolaAt B S μ q γ t x = tensor γ (μ*q) (B x) (Material.F S t x) := by
  rw [piolaAt,stress_image j]
  rfl

theorem tensor_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : E} {b : E → Space} {L : E → Matrix} (a : ContDiffAt ℝ 1 L y)
    (c : ContDiffAt ℝ 1 b y) (p γ : ℝ) (h : 0 < (L y).det) :
    ContDiffAt ℝ 1 (fun z => tensor γ p (b z) (L z)) y := by
  have i : (L y).IsInvertible :=
    ⟨(LinearMap.equivOfDetNeZero (L y).toLinearMap h.ne').toContinuousLinearEquiv,rfl⟩
  have d : ContDiffAt ℝ 1 (fun z => (L z).det) y := material_det.contDiffAt.comp y a
  have g := cauchy_smooth ((d.inv h.ne').smul (a.clm_apply c))
    ((contDiffAt_const (c:=p)).mul (d.rpow_const_of_ne (p:=-γ) h.ne'))
  have j := (i.contDiffAt_map_inverse (n:=1)).comp y a
  exact d.smul (g.clm_comp (adjoint_smooth.contDiffAt.comp y j))

abbrev Parameter (ι : Type) := ℝ × (ι → ℝ)
abbrev Observation := Space × Space × Matrix

def observe (X : Space → Space) (x : Space) : Observation := (x,X x,fderiv ℝ X x)

def frame (S : ℝ → Space ≃ₜ Space) (Y : ι → Space → Space) (p : Parameter ι) (x : Space) :=
  Material.F S p.1 x + fderiv ℝ (shift Y p.2) x

def integrand (S : ℝ → Space ≃ₜ Space) (Y : ι → Space → Space) (B : Space → Space)
    (μ q σ γ : ℝ) (p : Parameter ι) (b : Observation) :=
  Material.contract (tensor γ (μ*q) (B b.1) (frame S Y p b.1)) b.2.2 +
    μ*σ*⟪b.2.1,Material.acceleration S p.1 b.1⟫

theorem frame_zero (S : ℝ → Space ≃ₜ Space) (Y : ι → Space → Space) (x : Space) :
    frame S Y 0 x = Material.F S 0 x := by
  have c : shift Y 0 = 0 := funext (shift_zero _)
  simp [frame,c]

theorem smooth (a : Cubic S) (i : S 0 = Homeomorph.refl _)
    (y : Columns D Y) (c : ContDiffAt ℝ 1 B x)
    (μ q σ γ : ℝ) (w : Space) (A : Matrix) :
    ContDiffAt ℝ 1 (Function.uncurry (integrand S Y B μ q σ γ)) (0,x,w,A) := by
  have j : ContDiff ℝ 1 (fun z : Parameter ι × Observation => frame S Y z.1 z.2.1) :=
    ((smooth_F a.regular).comp (contDiff_fst.fst.prodMk contDiff_snd.fst)).add
      ((y.frame.of_le (by norm_num)).comp (contDiff_fst.snd.prodMk contDiff_snd.fst))
  have b := tensor_smooth (y:=((0,x,w,A):Parameter ι × Observation)) j.contDiffAt
    (c.comp (f:=fun z : Parameter ι × Observation => z.2.1) _ contDiffAt_snd.fst) (μ*q) γ
    (by
      change 0 < (frame S Y 0 x).det
      rw [frame_zero]
      change 0 < Material.J S 0 x
      rw [first_J i]
      exact zero_lt_one)
  have g : ContDiff ℝ 1 (fun z : Parameter ι × Observation =>
      Material.acceleration S z.1.1 z.2.1) :=
    a.force.comp (contDiff_fst.fst.prodMk contDiff_snd.fst)
  exact ((TauCeti.traceCLM ℝ Space).contDiff.contDiffAt.comp _
    ((adjoint_smooth.contDiffAt.comp _ b).clm_comp contDiffAt_snd.snd.snd)).add
      (contDiffAt_const.mul (contDiffAt_snd.snd.fst.inner ℝ g.contDiffAt))

end Galerkin

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
