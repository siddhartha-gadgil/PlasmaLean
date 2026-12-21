/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStressBalance

/-! # Distributional balance for an analytic collar at physical amplitude -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Stress

open PhaseData

open scoped Classical

def Sheet (P : Poly) (R z : ℝ → ℝ → ℝ) (V : Space → Space) (δ L μ p q : ℝ) :=
  let collar := Metric.thickening δ (range (torusMap R z))
  VacuumField domain (L • target P) ∧ VacuumField collar (L • V) ∧
  Equilibrium (core R z ∪ collar) μ ((core R z).piecewise (fun _ => p) (fun _ => q))
    ((core R z).piecewise (L • target P) (L • V))

theorem sheet_balance {P : Poly} {R z : ℝ → ℝ → ℝ} {V : Space → Space}
    {δ L μ p q ι t x r a b : ℝ} (hh : IsHarmonic P) (h : IrrationalTorus P R z ι)
    (c : ConfiningCore (L • target P) R z a b)
    (tr : AnalyticTrace (torusMap R z) (target P ∘ torusMap R z) t x r)
    (pd : 0 < δ) (vac : VacuumField (Metric.thickening δ (range (torusMap R z))) V)
    (val : ∀ y, V (torusMap R z y) = tr.X y)
    (pm : 0 < μ) (scale : L^2*t = μ*(p-q)) : Sheet P R z V δ L μ p q := by
  have one := amplitude_vacuum hh L
  have two := vac.smul L
  refine ⟨one,two,balance h.2.2.2.2.1 c.op c.compact one two c.regular ?_
    (Metric.self_subset_thickening pd _) (field_tangent h L) ?_ pm ?_⟩
  · rintro _ ⟨⟨s,u⟩,rfl⟩
    have e : torusMap R z (s,u) = Axis.position u (R s u-1) (z s u) := by
      unfold torusMap
      simpa using cyl_position u (R s u-1,z s u)
    rw [e]
    exact position_mem _ _ _ (by linarith [(h.2.1 1 one_pos).R_pos s u])
  · intro y
    obtain ⟨v,w,_,e,_⟩ := tr.flow y
    exact ⟨L • (v,w),by rw [map_smul,e,Pi.smul_apply,val]⟩
  · intro y
    rw [Pi.smul_apply,Pi.smul_apply,val,norm_smul,norm_smul,mul_pow,mul_pow,tr.jump,
      Real.norm_eq_abs,sq_abs,Function.comp_apply]
    linear_combination 2*scale

end Stress

end PlasmaLean.Circular.Construction.Flow
