/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchGalerkinProjection

/-! # Pointwise material force as a Piola divergence -/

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

namespace Third

open Quadratic


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {Q : ℝ → Space ≃ₜ Space} {d : ℝ → Plane → ℝ}

variable {z : Plane} {a : ℝ × Space}
variable {P : ℝ → Plane → ℝ}
variable {S T : ℝ → Space ≃ₜ Space} {L₀ : Set (Space → Space)} {τ δ₀ : ℝ}
variable {B : Space → Space} {c e : Space}


/-- The pushed magnetic field, evaluated at the material point. -/
def frozen (B : Space → Space) (Q : ℝ → Space ≃ₜ Space) (t : ℝ) (x : Space) :=
  (Material.J Q t x)⁻¹ • Material.F Q t x (B x)

/-- Total pressure evaluated in the same coordinates. -/
def pressure (B : Space → Space) (Q : ℝ → Space ≃ₜ Space) (μ q γ t : ℝ) (x : Space) :=
  ‖frozen B Q t x‖^2/2 + μ*q*(Material.J Q t x)^(-γ)

theorem regular (a : Regular Q) (j : 0 < Material.J Q t x) (h : ContDiffAt ℝ 1 B x)
    (μ q γ : ℝ) :
    ContDiffAt ℝ 1 (frozen B Q t) x ∧ ContDiffAt ℝ 1 (pressure B Q μ q γ t) x := by
  have i : ContDiff ℝ 1 (Material.J Q t) := (smooth_J a).comp (contDiff_const.prodMk contDiff_id)
  have f : ContDiff ℝ 1 (Material.F Q t) := (smooth_F a).comp (contDiff_const.prodMk contDiff_id)
  have d : ContDiffAt ℝ 1 (frozen B Q t) x :=
    (i.contDiffAt.inv j.ne').smul (f.contDiffAt.clm_apply h)
  exact ⟨d,((d.norm_sq ℝ).div_const _).add (contDiffAt_const.mul
    (i.contDiffAt.rpow_const_of_ne j.ne'))⟩

theorem vector (j : 0 < Material.J Q t x) (B : Space → Space) (μ q γ : ℝ) (c : Space) :
    surfaceVector B Q μ q γ t (fun _ => c) x =
      ⟪frozen B Q t x,c⟫ • B x -
        pressure B Q μ q γ t x • fluxPull (Q t) (fun _ => c) x := by
  simp only [surfaceVector,piolaAt,piola,stress_image j,map_smulₛₗ,starRingEnd_apply,
    star_trivial,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
    cauchy_symm]
  change Material.J Q t x • ((Material.F Q t x).inverse
    (⟪frozen B Q t x,c⟫ • frozen B Q t x - pressure B Q μ q γ t x • c)) =
      _ - _ • (Material.J Q t x • (Material.F Q t x).inverse c)
  rw [map_sub,map_smul,map_smul,smul_sub,smul_comm (Material.J Q t x) ⟪_,_⟫,
    smul_comm (Material.J Q t x) (pressure _ _ _ _ _ _ _)]
  simp only [frozen,map_smul,(invertible j).inverse_apply_self,smul_inv_smul₀ j.ne']

theorem div_vector (a : Regular Q) (j : 0 < Material.J Q t x)
    (h : ContDiffAt ℝ 1 B x) (b : fieldDiv B x = 0) (μ q γ : ℝ) (c : Space) :
    fieldDiv (surfaceVector B Q μ q γ t (fun _ => c)) x =
      ⟪fderiv ℝ (frozen B Q t) x (B x),c⟫ -
        fderiv ℝ (pressure B Q μ q γ t) x (fluxPull (Q t) (fun _ => c) x) := by
  have i : ContDiff ℝ 1 (Material.J Q t) := (smooth_J a).comp (contDiff_const.prodMk contDiff_id)
  have g : surfaceVector B Q μ q γ t (fun _ => c) =ᶠ[𝓝 x]
      (fun y => ⟪frozen B Q t y,c⟫ • B y) -
        (fun y => pressure B Q μ q γ t y • fluxPull (Q t) (fun _ => c) y) := by
    filter_upwards [i.continuous.continuousAt.eventually (lt_mem_nhds j)] with y hy
    exact vector hy B μ q γ c
  obtain ⟨d,r⟩ := regular a j h μ q γ
  obtain ⟨w,u⟩ := pull_div a j (contDiff_const (c:=c))
  have l := d.differentiableAt one_ne_zero
  have n := r.differentiableAt one_ne_zero
  have m := h.differentiableAt one_ne_zero
  have k := w.differentiableAt one_ne_zero
  have s := l.inner ℝ (differentiableAt_const c)
  have a₁ : DifferentiableAt ℝ (fun y => ⟪frozen B Q t y,c⟫ • B y) x := s.smul m
  have a₂ : DifferentiableAt ℝ (fun y => pressure B Q μ q γ t y •
      fluxPull (Q t) (fun _ => c) y) x := n.smul k
  rw [fieldDiv,g.fderiv_eq,fderiv_sub a₁ a₂,divOp_sub,← fieldDiv,← fieldDiv,
    fieldDiv_smul s m,fieldDiv_smul n k,u,b,QSRank.along,QSRank.along,
    fderiv_inner_apply ℝ l (differentiableAt_const c)]
  simp [fieldDiv,divOp]

end Third

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
