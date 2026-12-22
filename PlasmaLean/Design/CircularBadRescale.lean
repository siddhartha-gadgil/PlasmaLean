/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBadConstruction
public import PlasmaLean.Design.CircularBadNormalize

/-! # A common field scaling preserves both pressure equations -/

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

theorem rescale_stack {p : Poly} {ι : ℝ} {R z S w : ℝ → ℝ → ℝ} {V : Set Space}
    {G : Space → Space} {μ P Q H L l s t x r y : ℝ}
    (o : IrrationalTorus p R z ι) (vac : VacuumField domain (target p))
    (pm : 0 < μ) (pl : 0 < L)
    (a : WindingTrace (torusMap R z) (target p ∘ torusMap R z) t x r 0)
    (val : ∀ v, G (torusMap R z v) = a.X v)
    (az : AnalyticOnNhd ℝ (torusMap S w) univ)
    (tgo : ∀ v, ∃ u, fderiv ℝ (torusMap S w) v u = (l • G) (torusMap S w v))
    (ei : l^2*t = μ*(P-Q)) (eo : l^2*s = μ*(Q-H))
    (old : ExactStack R z S w V (L • target p) G L μ P H (H-L^2*s/μ) y 0) :
    ExactStack R z S w V (l • target p) G l μ P Q H y 0 := by
  obtain ⟨δ,W,_,d,_,vg,_,_,⟨u,k,pk,eq,tr,_⟩,_⟩ := old
  rw [sub_sub_cancel,mul_div_cancel₀ _ pm.ne'] at eq
  have us := mul_left_cancel₀ (pow_ne_zero 2 pl.ne') eq
  have v : VacuumField V (l • G) := by
    have e : (l/L) • (L • G) = l • G := by rw [smul_smul,div_mul_cancel₀ _ pl.ne']
    rw [← e]
    exact vg.smul _
  refine exact_stack ?_ (vac.smul _) v (Stress.field_tangent o l) ?_ tgo pm ?_ tr pk
    (by rwa [us]) (tr.collar az d.outer)
  · intro U sub
    exact ⟨d.inner,d.outer,d.oi,d.oo,d.ci,d.co,d.nested,d.first,d.middle,d.inside,
      fun z hz => ⟨(d.outside hz).1,sub hz⟩⟩
  · intro q
    obtain ⟨v,w,_,hv,_⟩ := a.flow q
    exact ⟨l • (v,w),by rw [map_smul,hv,Pi.smul_apply,val]⟩
  intro q
  rw [Pi.smul_apply,Pi.smul_apply,val,norm_smul,norm_smul,mul_pow,mul_pow,a.jump,
    Real.norm_eq_abs,sq_abs,Function.comp_apply]
  linear_combination 2*ei

end Persist

end PlasmaLean.Circular.Construction.Flow
