/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFloor

/-! # Differentiability of the frozen trial stress at a nonsingular chart -/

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

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


abbrev Matrix := Space →L[ℝ] Space

def law (b : Space) (p : ℝ) (A : Matrix) :=
  piola A (cauchy (A.det⁻¹ • A b) (p*A.det^(-(4/3:ℝ))))

theorem adjoint_smooth : ContDiff ℝ 1 (fun A : Matrix => A.adjoint) := by
  let L : Matrix →L[ℝ] Matrix := ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  exact L.contDiff

theorem cauchy_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {b : E → Space} {p : E → ℝ} (c : ContDiffAt ℝ 1 b x) (e : ContDiffAt ℝ 1 p x) :
    ContDiffAt ℝ 1 (fun y => cauchy (b y) (p y)) x := by
  let L : Space →L[ℝ] Space →L[ℝ] Matrix := InnerProductSpace.rankOne ℝ
  have j : ContDiff ℝ 1 L := ContinuousLinearMap.contDiff (𝕜:=ℝ) (n:=1) (E:=Space) (F:=Space →L[ℝ] Matrix) L
  have d : ContDiffAt ℝ 1 (fun y => L (b y)) x := j.contDiffAt.comp x c
  have i : ContDiffAt ℝ 1 (fun y => InnerProductSpace.rankOne ℝ (b y) (b y)) x :=
    d.clm_apply c
  have q := (((c.norm_sq ℝ).div_const (2:ℝ)).add e).smul
    (contDiffAt_const (c:=ContinuousLinearMap.id ℝ Space))
  exact i.sub q

theorem law_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {b : E → Space} {A : E → Matrix} (a : ContDiffAt ℝ 1 A x) (c : ContDiffAt ℝ 1 b x)
    (p : ℝ) (h : 0 < (A x).det) (i : (A x).IsInvertible) :
    ContDiffAt ℝ 1 (fun y => law (b y) p (A y)) x := by
  have d : ContDiffAt ℝ 1 (fun y => (A y).det) x := material_det.contDiffAt.comp x a
  have g := cauchy_smooth ((d.inv h.ne').smul (a.clm_apply c))
    ((contDiffAt_const (c:=p)).mul (d.rpow_const_of_ne (p:=-(4/3:ℝ)) h.ne'))
  have j := (i.contDiffAt_map_inverse (n:=1)).comp x a
  exact d.smul (g.clm_comp (adjoint_smooth.contDiffAt.comp x j))

theorem law_eq (j : 0 < Material.J R t x) (B : Space → Space) (μ p : ℝ) :
    piolaAt B R μ p (4/3) t x = law (B x) (μ*p) (Material.F R t x) := by
  rw [piolaAt,stress_image j]
  rfl

theorem smooth_stress (a : Regular R) (j : 0 < Material.J R t x)
    (k : ContDiffAt ℝ 1 B x) (μ p : ℝ) :
    ContDiffAt ℝ 1 (Function.uncurry (piolaAt B R μ p (4/3))) (t,x) := by
  have b : ContDiffAt ℝ 1 (fun y : ℝ × Space => B y.2) (t,x) :=
    k.comp _ contDiffAt_snd
  apply (law_smooth (smooth_F a).contDiffAt b (μ*p) j (invertible j)).congr_of_eventuallyEq
  filter_upwards [(smooth_J a).continuous.continuousAt.eventually (lt_mem_nhds j)] with y hy
  exact law_eq hy B μ p

theorem first_stress (z : R 0 = Homeomorph.refl _) (B : Space → Space) (μ p : ℝ) (x : Space) :
    piolaAt B R μ p (4/3) 0 x = cauchy (B x) (μ*p) := by
  have j : Material.F R 0 x = ContinuousLinearMap.id ℝ Space := by
    rw [Material.F,z]; exact fderiv_id
  have h : Material.J R 0 x = 1 := by rw [Material.J,j]; exact LinearMap.det_id
  rw [piolaAt,stress_image (show 0 < Material.J R 0 x from h.symm ▸ zero_lt_one),h,j,piola]
  simp [ContinuousLinearMap.det]

theorem contract_mul (s : ℝ) (A B : Matrix) :
    Material.contract (s • A) B = s * Material.contract A B := by
  rw [Material.contract,Material.contract,map_smulₛₗ,starRingEnd_apply,star_trivial,
    ContinuousLinearMap.smul_comp,map_smul,smul_eq_mul]

theorem contract_diff (A B C : Matrix) :
    Material.contract (A-B) C = Material.contract A C - Material.contract B C := by
  rw [Material.contract,Material.contract,Material.contract,map_sub,ContinuousLinearMap.sub_comp,map_sub]

theorem contract_cont {X : Type} [TopologicalSpace X] {x : X} {A B : X → Matrix}
    (a : ContinuousAt A x) (b : ContinuousAt B x) :
    ContinuousAt (fun y => Material.contract (A y) (B y)) x :=
  (TauCeti.traceCLM ℝ Space).continuous.continuousAt.comp
    ((adjoint_smooth.continuous.continuousAt.comp a).clm_comp b)

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
