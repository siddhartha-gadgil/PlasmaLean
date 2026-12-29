/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAll

/-! # Similarity generators and covariance of the tangent Piola law -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {A₀ B₀ : Matrix} {k : ℝ} {c : Space}
variable {d : ℝ × Space}


/-- A constant gradient whose symmetric part is isotropic.
The skew part and translation are arbitrary. -/
def Similar (L : Matrix) (k : ℝ) :=
  ∀ z, ⟪L z,z⟫ = k*‖z‖^2

def spin (L : Matrix) (c : Space) (x : Space) := L x + c

def opposite (L : Matrix) (k : ℝ) : Matrix :=
  (-k) • ContinuousLinearMap.id ℝ Space - L

theorem spin_gradient (L : Matrix) (c x : Space) : fderiv ℝ (spin L c) x = L :=
  (L.hasFDerivAt.add_const c).fderiv

theorem spin_smooth (L : Matrix) (c : Space) : ContDiff ℝ 2 (spin L c) :=
  L.contDiff.add contDiff_const

theorem opposite_apply (L : Matrix) (k : ℝ) (x : Space) :
    opposite L k x = (-k) • x - L x := rfl

theorem skew_similar (h : A₀.adjoint = -A₀) (k : ℝ) :
    Similar (k • ContinuousLinearMap.id ℝ Space + A₀) k := by
  intro z
  have e := ContinuousLinearMap.adjoint_inner_left A₀ z z
  rw [h,real_inner_comm (A₀ z) z] at e
  change ⟪-A₀ z,z⟫ = _ at e
  rw [inner_neg_left] at e
  change ⟪k • z + A₀ z,z⟫ = _
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  linarith only [e]

namespace Similar

variable (a : Similar A₀ k)
include a

theorem pair (x y : Space) : ⟪A₀ x,y⟫ + ⟪x,A₀ y⟫ = 2*k*⟪x,y⟫ := by
  have h := a (x+y)
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,
    real_inner_comm x (A₀ y),a x,a y,norm_add_sq_real] at h
  linarith only [h]

theorem divergence : divOp A₀ = 3*k := by
  have e (j : Fin 3) : A₀ (Vacuum.coordVec j) j = k := by
    simpa [Vacuum.coordVec,PiLp.inner_apply] using a (Vacuum.coordVec j)
  rw [divOp,Fin.sum_univ_three,e,e,e]
  ring

theorem spin_div (c x : Space) : fieldDiv (spin A₀ c) x = 3*k := by
  rw [fieldDiv,spin_gradient,a.divergence]

theorem covariance (b : Space) (p : ℝ) (L : Matrix) :
    Material.contract (stressRate b p A₀) L =
      Material.contract (cauchy b p) ((opposite A₀ k).comp L) := by
  have e : divOp ((opposite A₀ k).comp L) = (-k)*divOp L - divOp (L.comp A₀) := by
    rw [opposite,ContinuousLinearMap.sub_comp,ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.id_comp,← trace_eq_div,map_sub,map_smul,smul_eq_mul,
      trace_cycle A₀ L,trace_eq_div,trace_eq_div]
  rw [tangent_law,contract_cauchy,e,ContinuousLinearMap.comp_apply,opposite_apply,
    inner_sub_right,real_inner_smul_right,inner_sub_left,real_inner_smul_left,
    a.divergence,real_inner_comm (A₀ b) b,a b]
  linear_combination a.pair b (L b)

omit a in
theorem test_gradient (c x : Space) : fderiv ℝ (opposite A₀ k ∘ spin A₀ c) x =
    (opposite A₀ k).comp A₀ := by
  rw [fderiv_comp x (opposite A₀ k).differentiableAt
    ((spin_smooth A₀ c).differentiable (by norm_num) x),spin_gradient]
  exact congrArg (fun M : Matrix => M.comp A₀) (opposite A₀ k).hasFDerivAt.fderiv

theorem spin_volume (B : Space → Space) (p : ℝ) (D : Set Space) (c : Space) :
    volumeRate D B (spin A₀ c) p = ∫ x in D, first (opposite A₀ k ∘ spin A₀ c) B p x := by
  apply integral_congr_ae
  filter_upwards with x
  rw [spin_gradient,a.covariance,← test_gradient c x,contract_first]

end Similar

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
