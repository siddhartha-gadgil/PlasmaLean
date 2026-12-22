/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBadContact
public import PlasmaLean.Design.CircularBadTrace

/-! # Forced alignment on the inner sheet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open Stress PhaseData

theorem stack_contact_inner {p : Poly} {S w A c : ℝ → ℝ → ℝ} {W : Space → Space}
    {L μ P Q H ν t y r κ : ℝ} {V : Set Space}
    (o : IrrationalTorus p S w κ) (op : IsOpen V) (pl : 0 < L) (pt : 0 < t)
    (tr : WindingTrace (torusMap S w) (target p ∘ torusMap S w) t y r 0)
    (val : ∀ v, W (torusMap S w v) = tr.X v)
    (z₁ : ZeroPeriod (torusMap S w) (L • target p))
    (z₂ : ZeroPeriod (torusMap S w) (L • W))
    (stack : ExactStack S w A c V (L • target p) W L μ P Q H ν 0) :
    ∃ q, ∃ l : ℝ, (L • target p) (torusMap S w q) = l • (L • W) (torusMap S w q) ∧
      |l| < 1 := by
  obtain ⟨_,_,_,d,vf,vg,_⟩ := stack
  have a := zero_trace d.inner (show IsOpen domain from
    isOpen_lt continuous_const (by unfold r2; fun_prop))
    (fun _ h => (d.inside h).1) vf (field_tangent o L) z₁
  have b := zero_trace d.inner op (fun _ h => (d.inside h).2) vg (by
    intro q
    obtain ⟨v,u,_,hv,_⟩ := tr.flow q
    exact ⟨L • (v,u),by change fderiv ℝ (torusMap S w) q (L • (v,u)) = _; rw [map_smul,hv,Pi.smul_apply,val]⟩) z₂
  apply trace_contact a b
  intro q
  simp only [Function.comp_apply,Pi.smul_apply,val,norm_smul,mul_pow,tr.jump,Real.norm_eq_abs,sq_abs]
  exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (by positivity)) (by positivity)

end Persist

end PlasmaLean.Circular.Construction.Flow
