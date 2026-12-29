/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorMHDLaws

/-! # A curl-free background solves the comparison equation locally -/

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

namespace Interior.MHD

open Hyperbolic

variable {μ p ρ γ T t R : ℝ} {a x : Space}
    {χ : Space → ℝ} {B V : Space → Space} {u : ℝ → Profile Index}
    {I : Set ℝ} {Ω : Set Space}

def launch (V B : Space → Space) : Profile Index := fun x => pack 1 (V x) (B x)
def quiet (B : Space → Space) : ℝ → Profile Index := fun _ => launch 0 B

theorem launch_regular {n : ℕ∞ω} (v : ContDiffAt ℝ n V x) (b : ContDiffAt ℝ n B x) :
    ContDiffAt ℝ n (launch V B) x := by
  apply contDiffAt_pi.mpr
  rintro (_|i|i)
  · exact contDiffAt_const
  · exact (contDiffAt_piLp 2).mp v i
  exact (contDiffAt_piLp 2).mp b i

theorem quiet_regular (c : ContDiffAt ℝ 2 B x) (t : ℝ) :
    ContDiffAt ℝ 2 (Function.uncurry (quiet B)) (t,x) :=
  (launch_regular (V := 0) contDiffAt_const c).comp (t,x) contDiffAt_snd

theorem quiet_t (c : ContDiffAt ℝ 2 B x) (t : ℝ) : jet (quiet B) t x (1,0) = 0 := by
  have d := (launch_regular (V:=0) contDiffAt_const c).differentiableAt (by norm_num)
  change fderiv ℝ (launch 0 B ∘ Prod.snd) (t,x) (1,0) = 0
  rw [fderiv_comp _ d differentiableAt_snd,fderiv_snd]
  simp

theorem quiet_force (d : fieldCurl B x = 0) (μ p γ t : ℝ) :
    force (G (quiet B) t) (pressure μ p γ (quiet B) t) x = 0 := by
  have e : pressure μ p γ (quiet B) t = fun _ => μ*p := by
    funext y
    simp [pressure,N,quiet,launch]
  ext i
  rw [force_coord,e]
  erw [fderiv_const]
  change fderiv ℝ B x (B x) i -
    (∑ j, B x j * fderiv ℝ B x (coordVec i) j) - (0 : Space →L[ℝ] ℝ) (coordVec i) = 0
  have r := inner_apply_symm_of_curlOp_eq_zero d (coordVec i) (B x)
  rw [← adjoint_coord,← inner_coord,← inner_coord (ContinuousLinearMap.adjoint _ _),
    ContinuousLinearMap.adjoint_inner_right]
  simp [r,real_inner_comm (coordVec i)]

theorem quiet_contract (c : ContDiffAt ℝ 2 B x) (d : fieldCurl B x = 0)
    (μ p γ t : ℝ) (i : Index) :
    contract μ p γ (quiet B t x) (jet (quiet B) t x) i = 0 := by
  have h := quiet_regular c t
  have a : trace (jet (quiet B) t x) = 0 := by
    rw [trace_eq h]
    change fieldDiv (fun _ => 0) x = 0
    simp [fieldDiv,divOp]
  rcases i with y | j | j
  · cases y
    change contract μ p γ _ _ den = 0
    rw [density_row,a,mul_zero]
  · change contract μ p γ _ _ (vel j) = 0
    rw [← force_contract h (by norm_num [quiet,launch,den,pack]),quiet_force d]
    rfl
  change contract μ p γ _ _ (mag j) = 0
  rw [induction_row,a,zero_mul,sub_zero,← space_read h vel]
  change fderiv ℝ (fun _ : Space => (0:Space)) x _ j = 0
  simp

end Interior.MHD

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
