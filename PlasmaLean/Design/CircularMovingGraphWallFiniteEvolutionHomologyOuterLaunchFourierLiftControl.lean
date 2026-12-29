/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFourierLiftCharts

/-! # Localized angular extensions with first-derivative estimates -/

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




namespace FourierTest

private theorem cutoff {S O : Set Space} (cp : IsCompact S) (op : IsOpen O) (sub : S ⊆ O) :
    ∃ (χ : Space → ℝ) (M : ℝ), 0 ≤ M ∧ ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ O ∧ (∀ x ∈ S, χ x = 1) ∧
      ∀ x ∈ tsupport χ, ‖χ x‖ + ‖fderiv ℝ χ x‖ ≤ M := by
  obtain ⟨δ,pδ,hδ⟩ := cp.exists_cthickening_subset_open op sub
  obtain ⟨χ,smooth,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2)
    isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' pδ (half_lt_self pδ) S)
  have subχ : tsupport χ ⊆ cthickening δ S := by
    unfold tsupport
    rw [supp]
    exact closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
  have comp : IsCompact (tsupport χ) := cp.cthickening.of_isClosed_subset (isClosed_tsupport χ) subχ
  have c : ContDiff ℝ 2 χ := by simpa using smooth
  obtain ⟨M,hM⟩ := comp.exists_bound_of_continuousOn
    (c.continuous.norm.add (c.continuous_fderiv (by norm_num)).norm).continuousOn
  refine ⟨χ,|M|,abs_nonneg _,c,comp,subχ.trans hδ,
    fun x hx => (one x).mp (self_subset_cthickening S hx),fun x hx => ?_⟩
  exact (le_abs_self _).trans ((hM x hx).trans (le_abs_self M))

def vertical (A : Space → Plane) (h : Plane → ℝ) (w : Space) (x : Space) := h (A x) • w

theorem vertical_bound {A : Space → Plane} {B : ℝ} {x : Space} (e : x ∈ chartSet A B)
    {h : Plane → ℝ} (c : ContDiff ℝ 2 h) (p : Periodic h) (w : Space) :
    ContDiffAt ℝ 2 (vertical A h w) x ∧
      ∀ R : ℝ, 0 ≤ R → (∀ z, ‖h z‖ ≤ R ∧ ‖fderiv ℝ h z‖ ≤ R) →
        ‖vertical A h w x‖ + ‖fderiv ℝ (vertical A h w) x‖ ≤ (1+B)*‖w‖*R := by
  obtain ⟨a,ca,eq,d⟩ := e
  have l : vertical A h w =ᶠ[𝓝 x] (fun y => (h ∘ a) y • w) :=
    eq.mono fun z hz => congrArg (fun t : ℝ => t • w) (hz h p)
  have g := c.contDiffAt.comp x ca
  refine ⟨(g.smul (contDiffAt_const (c:=w))).congr_of_eventuallyEq l,fun R pr b => ?_⟩
  rw [l.eq_of_nhds,l.fderiv_eq,norm_smul,fderiv_smul_const (g.differentiableAt (by norm_num)),
    ContinuousLinearMap.norm_smulRight_apply,fderiv_comp x (c.differentiable (by norm_num) _)
      (ca.differentiableAt (by norm_num))]
  have v := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ h (a x)) (fderiv ℝ a x)).trans
    (mul_le_mul (b (a x)).2 d (norm_nonneg _) pr)
  exact (add_le_add (mul_le_mul_of_nonneg_right (b (a x)).1 (norm_nonneg w))
    (mul_le_mul_of_nonneg_right v (norm_nonneg w))).trans_eq (by ring)

theorem extensions {Ψ : Space ≃ₜ Space} (o : CurvedFace) (c : RegularMove Ψ)
    {W : Set Space} (op : IsOpen W) (sub : range (movedPoint Ψ o) ⊆ W) (w : Space) :
    ∃ K > (0:ℝ), ∀ h : Plane → ℝ, ContDiff ℝ 2 h → Periodic h →
      ∃ Z : Space → Space, ContDiff ℝ 2 Z ∧ HasCompactSupport Z ∧ EqOn Z 0 Wᶜ ∧
        (∀ z, Z (movedPoint Ψ o z) = h z • w) ∧
        ∀ R : ℝ, 0 ≤ R → (∀ z, ‖h z‖ ≤ R ∧ ‖fderiv ℝ h z‖ ≤ R) →
          ∀ x, ‖fderiv ℝ Z x‖ ≤ K*R := by
  obtain ⟨A,B,b,t,d⟩ := charts o c
  obtain ⟨χ,M,pM,cχ,comp,supp,one,bχ⟩ := cutoff (FiniteLift.compact_surface Ψ o)
    (op.inter isOpen_interior) (subset_inter sub d)
  refine ⟨M*((1+B)*‖w‖)+1,by positivity,fun h ch ph => ?_⟩
  let V := vertical A h w
  have ss : tsupport (χ • V) ⊆ tsupport χ := tsupport_smul_subset_left χ V
  have cb (x) (hx : x ∈ tsupport χ) := vertical_bound
    (interior_subset (s:=chartSet A B) (supp hx).2) ch ph w
  have outside (x) (hx : x ∉ tsupport χ) : χ • V =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun bad => hx (ss bad))
  refine ⟨χ • V,contDiff_iff_contDiffAt.mpr (fun x => ?_),comp.smul_right,?_,?_,?_⟩
  · by_cases hx : x ∈ tsupport χ
    · exact cχ.contDiffAt.smul (cb x hx).1
    exact contDiffAt_const.congr_of_eventuallyEq (outside x hx)
  · exact fun _ hx => image_eq_zero_of_notMem_tsupport (fun hz => hx (supp (ss hz)).1)
  · intro z
    change χ (movedPoint Ψ o z) • V (movedPoint Ψ o z) = _
    rw [one _ (mem_range_self z),one_smul]
    exact congrArg (fun y : ℝ => y • w) (t _ ph z)
  intro R r u x
  by_cases hx : x ∈ tsupport χ
  · have bv := cb x hx
    have k := FiniteLift.product_cost (cχ.differentiable (by norm_num) x)
      (bv.1.differentiableAt (by norm_num))
    refine (le_add_of_nonneg_left (norm_nonneg _)).trans (k.trans ?_)
    refine (mul_le_mul (bχ x hx) (bv.2 R r u) (by positivity) pM).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) r
  rw [(outside x hx).fderiv_eq,fderiv_zero,Pi.zero_apply,norm_zero]
  positivity

end FourierTest

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
