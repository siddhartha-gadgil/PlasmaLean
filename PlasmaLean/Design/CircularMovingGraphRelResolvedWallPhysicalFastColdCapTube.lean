/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import PlasmaLean.Theory.Fields.ShellTheorem
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCapIntegral

/-! # An exactly integrable Gaussian bound for the parabolic cap -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual
open Forms
namespace Cap
variable {O : Set Space} {d n₀ : ℝ} {z₀ y₀ p n : Space} {h q₀ B t ξ : ℝ} {b : Surface O} {f : Space → ℝ} {V : Space → Space}

open Real
variable {a b₀ : ℝ}

def halfline (a : ℝ) : ℝ → ℝ :=
  (Ici (0:ℝ)).indicator (fun s => Real.exp (-a*s))

def radial (b : ℝ) (v : ℝ × ℝ) :=
  Real.exp (-b*(v.1^2+v.2^2))

def tube (a b : ℝ) (x : ℝ × ℝ × ℝ) :=
  radial b x.2 * halfline a (x.1 + 0.001*(x.2.1^2+x.2.2^2))

theorem halfline_eval (h : 0 < a) :
    Integrable (halfline a) ∧ ∫ t, halfline a t = a⁻¹ := by
  have j := Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h) 0)
  refine ⟨j.integrable_indicator measurableSet_Ici,?_⟩
  rw [halfline,integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,
    integral_exp_mul_Ioi (neg_lt_zero.mpr h)]
  simp

theorem radial_eval (h : 0 < b₀) :
    Integrable (radial b₀) ∧ ∫ v, radial b₀ v = Real.pi/b₀ := by
  let f := fun x : ℝ => Real.exp (-b₀*x^2)
  have l : radial b₀ = fun v => f v.1 * f v.2 := by
    ext v; rw [radial,mul_add,Real.exp_add]
  have i : Integrable f := integrable_exp_neg_mul_sq h
  rw [l,Measure.volume_eq_prod]
  refine ⟨i.mul_prod i,?_⟩
  rw [integral_prod_mul,show (∫ x, f x) = Real.sqrt (Real.pi/b₀) from integral_gaussian b₀,
    Real.mul_self_sqrt (by positivity)]

theorem tube_nonneg (a b : ℝ) (x : ℝ × ℝ × ℝ) : 0 ≤ tube a b x :=
  mul_nonneg (Real.exp_pos _).le (indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)

theorem tube_eval (h : 0 < a) (k : 0 < b₀) :
    Integrable (tube a b₀) ∧ ∫ x, tube a b₀ x = Real.pi/b₀ * a⁻¹ := by
  obtain ⟨f,i⟩ := halfline_eval h
  obtain ⟨j,l⟩ := radial_eval k
  have d (v : ℝ × ℝ) :
      (∫ x : ℝ, tube a b₀ (x,v)) = radial b₀ v * a⁻¹ := by
    simp only [tube,integral_const_mul,integral_add_right_eq_self,i]
  have m : Measurable (halfline a) :=
    Measurable.indicator (by fun_prop) measurableSet_Ici
  have e : Measurable (tube a b₀) :=
    (show Measurable (fun x : ℝ × ℝ × ℝ => radial b₀ x.2) from by unfold radial; fun_prop).mul
      (m.comp (by fun_prop))
  have p : Integrable (tube a b₀) := by
    rw [Measure.volume_eq_prod,integrable_prod_iff' e.aestronglyMeasurable]
    refine ⟨ae_of_all _ (fun v => ?_),?_⟩
    · exact (f.comp_add_right (0.001*(v.1^2+v.2^2))).const_mul (radial b₀ v)
    simp only [Real.norm_of_nonneg (tube_nonneg _ _ _),d]
    exact j.mul_const _
  refine ⟨p,?_⟩
  rw [Measure.volume_eq_prod] at p ⊢
  rw [integral_prod_symm _ p]
  simp only [d,integral_mul_const,l]

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
