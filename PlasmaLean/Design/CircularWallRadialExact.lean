/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallMinimumShellEndpoints

/-! # Gluing local primitives of continuous one-forms along radial segments -/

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

abbrev BoxForm := BoxPoint → BoxPoint →L[ℝ] ℝ

def radialIntegral (A : BoxForm) (b : ℝ) (x : BoxPoint) :=
  ∫ t in (0:ℝ)..b, A (t • x) x

theorem radial_exact {S : Set BoxPoint} (op : IsOpen S) (cv : Convex ℝ S) (z : 0 ∈ S)
    {A : BoxForm} (ca : ContinuousOn A S)
    (loc : ∀ p ∈ S, ∃ f : BoxPoint → ℝ, ∀ᶠ q in 𝓝 p, HasFDerivAt f (A q) q)
    (x : BoxPoint) (hx : x ∈ S) : HasFDerivAt (radialIntegral A 1) (A x) x := by
  let I := Icc (0:ℝ) 1
  have seg {y : BoxPoint} (hy : y ∈ S) {t} (ht : t ∈ I) : t • y ∈ S := by
    simpa using cv hy z ht.1 (sub_nonneg.mpr ht.2) (show t+(1-t)=1 by ring)
  have int {y : BoxPoint} (hy : y ∈ S) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
      IntervalIntegrable (fun t : ℝ => A (t • y) y) volume a b :=
    ((ca.comp (show ContinuousOn (fun t : ℝ => t • y) (uIcc a b) by fun_prop)
      (fun _ ht => seg hy (uIcc_subset_Icc ha hb ht))).clm_apply continuousOn_const).intervalIntegrable
  let L := fun t : ℝ => t • A (t • x)
  let P := fun a b => HasFDerivAt (radialIntegral A b - radialIntegral A a) (L b - L a) x
  have localP (a) (ha : a ∈ I) : ∀ᶠ b in 𝓝[I] a, P a b := by
    obtain ⟨f,hf⟩ := loc _ (seg hx ha)
    have st : ContinuousAt (fun p : ℝ × BoxPoint => p.1 • p.2) (a,x) := by fun_prop
    have ev := st.eventually hf
    rw [nhds_prod_eq] at ev
    obtain ⟨T,hT,U,hU,sub⟩ := Filter.mem_prod_iff.mp ev
    obtain ⟨ε,pe,ballT⟩ := Metric.mem_nhds_iff.mp hT
    have ma : a ∈ ball a ε := mem_ball_self pe
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a pe)]
      with b hb hba
    have df (t : ℝ) (ht : t ∈ ball a ε) :
        HasFDerivAt (fun y => f (t • y)) (L t) x := by
      have hd : HasFDerivAt f (A (t • x)) (t • x) :=
        sub (show (t,x) ∈ T ×ˢ U from ⟨ballT ht,mem_of_mem_nhds hU⟩)
      simpa [L,Function.comp_def,ContinuousLinearMap.comp_smul] using
        hd.comp x ((hasFDerivAt_id x).const_smul t)
    apply ((df b hba).sub (df a ma)).congr_of_eventuallyEq
    filter_upwards [hU,op.mem_nhds hx] with y hy ys
    change (∫ t in (0:ℝ)..b, A (t • y) y) - (∫ t in (0:ℝ)..a, A (t • y) y) =
      f (b • y) - f (a • y)
    rw [← intervalIntegral.integral_add_adjacent_intervals (int ys (left_mem_Icc.mpr zero_le_one) ha)
      (int ys ha hb),add_sub_cancel_left]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => f (t • y)) _ (int ys ha hb)
    intro t ht
    have tt : t ∈ ball a ε := by
      rw [Real.ball_eq_Ioo] at ma hba ⊢
      exact ⟨(lt_min ma.1 hba.1).trans_le ht.1,ht.2.trans_lt (max_lt ma.2 hba.2)⟩
    have hd : HasFDerivAt f (A (t • y)) (t • y) :=
      sub (show (t,y) ∈ T ×ˢ U from ⟨ballT tt,hy⟩)
    exact hd.comp_hasDerivAt t (by simpa using (hasDerivAt_id' t).smul_const y)
  have all := isPreconnected_Icc.induction₂ P localP
    (fun a b c _ _ _ ab bc => by
      unfold P at *
      simpa using bc.add ab)
    (fun a b _ _ ab => by unfold P at *; simpa using ab.neg)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have zero : radialIntegral A 0 = 0 := by ext; simp [radialIntegral]
  simpa [P,L,zero] using all

end Persist

end PlasmaLean.Circular.Construction.Flow
