/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackLongitudeDecay
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # Exterior field extensions and square-integrable gradients -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.ExteriorDecay



open CoilControl
open scoped RealInnerProductSpace

open PhaseData



open Metric


theorem extend {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K U : Set Space} (ck : IsClosed K) (ou : IsOpen U) (sub : K ⊆ U)
    {f : Space → E} (cf : ContDiffOn ℝ 1 f U) :
    ∃ g : Space → E, ContDiff ℝ 1 g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨V,ov,kv,vu⟩ := normal_exists_closure_subset ck ou sub
  obtain ⟨W,ow,vw,wu⟩ := normal_exists_closure_subset isClosed_closure ou vu
  obtain ⟨χ,sm,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    ow isClosed_closure vw
  have ts : tsupport χ ⊆ U := by
    unfold tsupport
    rwa [supp]
  refine ⟨χ • f,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro x
    by_cases hx : x ∈ U
    · exact (show ContDiff ℝ 1 χ by simpa using sm).contDiffAt.smul
        (cf.contDiffAt (ou.mem_nhds hx))
    · apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp
        (show x ∉ tsupport χ from fun h => hx (ts h))] with y hy
      simp [show χ y = 0 from hy]
  · intro x hx
    filter_upwards [ov.mem_nhds (kv hx)] with y hy
    simp [(one y).mp (subset_closure hy)]

theorem square_integrable {Y : Space → Space} (cy : Continuous Y)
    {R C : ℝ} (pc : 0 < C) (bd : ∀ x, R < ‖x‖ → ‖Y x‖ ≤ C / ‖x‖^2) :
    MemLp Y 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm cy.aestronglyMeasurable).mpr
  let S := Metric.closedBall (0 : Space) (max R 1)
  have cp : IsCompact S := isCompact_closedBall _ _
  have cn := cy.norm.pow 2
  rw [← integrableOn_univ, ← union_compl_self S,integrableOn_union]
  refine ⟨cn.continuousOn.integrableOn_compact cp,?_⟩
  have dim : (Module.finrank ℝ Space : ℝ) < 4 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hi := (integrable_rpow_neg_one_add_norm_sq (μ := volume) dim).const_mul (4*C^2)
  apply Integrable.mono' hi.integrableOn cn.aestronglyMeasurable
  filter_upwards [ae_restrict_mem cp.measurableSet.compl] with x hx
  have he : max R 1 < ‖x‖ := by
    rw [← dist_zero_right]
    exact lt_of_not_ge (fun h => hx (Metric.mem_closedBall.mpr h))
  obtain ⟨hr,h1⟩ := max_lt_iff.mp he
  have px := zero_lt_one.trans h1
  change ‖‖Y x‖ ^ 2‖ ≤ 4*C^2 * (1 + ‖x‖^2) ^ (-(4:ℝ)/2)
  rw [Real.norm_of_nonneg (sq_nonneg _),show -(4:ℝ)/2 = -((2:ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by positivity),Real.rpow_natCast]
  refine (pow_le_pow_left₀ (norm_nonneg _) (bd x hr) 2).trans ?_
  have h : 1 + ‖x‖^2 ≤ 2 * ‖x‖^2 := by nlinarith
  have d := pow_le_pow_left₀ (by positivity) h 2
  field_simp
  nlinarith

theorem quadratic {C t : ℝ} (h : 1 ≤ t) :
    C * t ^ (-3 : ℝ) ≤ (|C| + 1) / t^2 := by
  have p := zero_lt_one.trans_le h
  rw [show (-3 : ℝ) = -((3:ℕ) : ℝ) by norm_num,Real.rpow_neg p.le,Real.rpow_natCast]
  field_simp
  nlinarith [le_abs_self C,abs_nonneg C]

end Persist.ExteriorDecay
end PlasmaLean.Circular.Construction.Flow
