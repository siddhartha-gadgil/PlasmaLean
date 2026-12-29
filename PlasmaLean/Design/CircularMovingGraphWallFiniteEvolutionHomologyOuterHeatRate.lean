/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterReference

/-! # Derivative of the pressure correction in the shape energy -/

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
variable {d : ℝ × Space}


theorem heat_rate (h : 0 < s) (g : 1 < γ) (p : ℝ) :
    HasDerivAt (fun y => heat p γ y 1) (2*p*(1-s^(-γ))) s := by
  have n := sub_ne_zero.mpr g.ne'
  have i := (hasDerivAt_id' s).rpow_const (p:=1-γ) (Or.inl h.ne')
  have j := (((i.sub (hasDerivAt_id' s)).sub
    (((hasDerivAt_id' s).const_sub 1).const_mul γ))).const_mul (2*p/(γ-1))
  have k : (fun y => heat p γ y 1) =ᶠ[𝓝 s]
      fun y => 2*p/(γ-1)*(y^(1-γ)-y-γ*(1-y)) := by
    filter_upwards [lt_mem_nhds h] with y hy
    rw [heat,one_div,Real.inv_rpow (le_of_lt hy),Real.rpow_sub hy,
      Real.rpow_one,div_eq_mul_inv y]
  apply (HasDerivAt.congr_of_eventuallyEq _ k)
  convert j using 1
  rw [show 1-γ-1 = -γ by ring]
  field_simp
  ring

def correction (p γ s : ℝ) := heat p γ ((1+s)^3) 1 - p * thermal s

theorem correction_rate (h : 0 < 1+s) (g : 1 < γ) (p : ℝ) :
    HasDerivAt (correction p γ) (-6*p*Jump.defect (1+s) γ) s := by
  have j := ((hasDerivAt_id' s).const_add 1).pow 3
  have i := ((heat_rate (pow_pos h 3) g p).comp s j).sub ((thermal_rate h).const_mul p)
  convert i using 1
  · rfl
  rw [Jump.defect,Real.rpow_neg (pow_nonneg h.le _) γ,← Real.inv_rpow (pow_nonneg h.le _),
    ← inv_pow]
  norm_num
  field_simp
  ring

def speed (f : ℝ → ℝ × Space) (t : ℝ) := deriv (fun s => (f s).1) t

theorem Comparison.speed_rate (a : Comparison E W R φ f M) (t : ℝ) :
    HasDerivAt (fun s => (f s).1) (speed f t) t :=
  (a.path.fst.differentiable (by norm_num) t).hasDerivAt

theorem Comparison.velocity (a : Comparison E W R φ f M) (t : ℝ) (hx : x ∈ closure E) :
    Material.velocity R t x = speed f t • x + deriv (fun s => (f s).2) t := by
  have c := (((a.speed_rate t).const_add 1).smul_const x).add
    ((a.path.snd.differentiable (by norm_num) t).hasDerivAt)
  exact (rate_R a.regular t x).unique (c.congr_of_eventuallyEq (Eventually.of_forall
    (fun s => a.applied s hx)))

theorem Comparison.velocity_div (a : Comparison E W R φ f M) (o : IsOpen E)
    (t : ℝ) (hx : x ∈ E) : fieldDiv (Material.velocity R t) x = 3 * speed f t := by
  have i : Material.velocity R t =ᶠ[𝓝 x] fun z =>
      speed f t • z + deriv (fun s => (f s).2) t := by
    filter_upwards [o.mem_nhds hx] with y hy
    exact a.velocity _ (subset_closure hy)
  have d : HasFDerivAt (fun z => speed f t • z + deriv (fun s => (f s).2) t)
      (speed f t • ContinuousLinearMap.id ℝ Space) x :=
    ((hasFDerivAt_id x).const_smul (speed f t)).add_const _
  rw [fieldDiv,i.fderiv_eq,d.fderiv,
    ← trace_eq_div,map_smul,smul_eq_mul,trace_eq_div]
  norm_num [divOp,coordVec,Fin.sum_univ_succ]
  ring

end Affine

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
