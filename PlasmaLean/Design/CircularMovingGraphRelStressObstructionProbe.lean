/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAfterReleaseStress
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-! # Positive exponential probes with controlled mass near a compact set -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

variable {D W : Set Space}

/-- Shrinking the exterior neighbourhood keeps the integral of any
continuous nonnegative density with positive mass below twice its mass. -/
theorem near_mass (d : IsCompact D) {f : Space → ℝ} (c : Continuous f)
    (p : 0 < ∫ x in D, f x) :
    ∃ r : ℝ, 0 < r ∧ (∫ x in thickening r D, f x) < 2 * ∫ x in D, f x := by
  let S (n : ℕ) := thickening (1/((n:ℝ)+1)) D
  have m : Antitone S := by
    intro i j h
    apply thickening_mono _ D
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have h : (⋂ n, S n) = D := by
    apply Set.Subset.antisymm
    · intro x hx
      rw [← d.isClosed.closure_eq,closure_eq_iInter_thickening]
      refine mem_iInter₂.mpr fun r hr => ?_
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < r from hr)
      exact thickening_mono hn.le D (mem_iInter.mp hx n)
    exact subset_iInter fun n => self_subset_thickening (by positivity) _
  have l := tendsto_setIntegral_of_antitone (μ:=volume) (f:=f) (s:=S)
    (fun _ => isOpen_thickening.measurableSet) m
    ⟨0,(c.continuousOn.integrableOn_compact d.cthickening).mono_set
      (thickening_subset_cthickening _ _)⟩
  rw [h] at l
  obtain ⟨n,e⟩ := (l.eventually (gt_mem_nhds (by linarith : (∫ x in D, f x) <
    2 * ∫ x in D, f x))).exists
  exact ⟨_,by positivity,e⟩

/-- Exponential tests grow in a fixed direction on the entire compact set.
Their mass off the set is less than the mass on the set. -/
theorem probe (d : IsCompact D) (p : 0 < volume D) (op : IsOpen W)
    (s : D ⊆ W) (X : Space) (k : ℝ) :
    ∃ g : Space → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ W ∧
      (∀ x, 0 ≤ g x) ∧ 0 < (∫ x in D, g x) ∧ (∫ x, g x) ≤ 2 * (∫ x in D, g x) ∧
      ∀ x ∈ D, ∀ Y, fderiv ℝ g x Y = g x * (k * ⟪X,Y⟫) := by
  let f (x : Space) := Real.exp (k * ⟪X,x⟫)
  have c : ContDiff ℝ ∞ f := (contDiff_const.mul (innerSL ℝ X).contDiff).exp
  have pf (x) : 0 < f x := Real.exp_pos _
  have h : 0 < ∫ x in D, f x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun x => (pf x).le) (c.continuous.continuousOn.integrableOn_compact d)]
    exact p.trans_le (measure_mono fun x hx => ⟨(pf x).ne',hx⟩)
  obtain ⟨r,pr,m⟩ := near_mass d c.continuous h
  obtain ⟨a,ca,range,one,ka,sa⟩ := d.exists_contDiff_cutoff_eventuallyEq_one
    (op.inter isOpen_thickening) (subset_inter s (self_subset_thickening pr D))
  have v (x : Space) : a x ∈ Icc (0:ℝ) 1 := range (mem_range_self _)
  let g (x : Space) := a x * f x
  have e (x) (hx : x ∈ D) : g =ᶠ[𝓝 x] f := by
    filter_upwards [one x hx] with y hy
    simp [g,hy]
  have i : (∫ x in D, g x) = ∫ x in D, f x :=
    setIntegral_congr_fun d.measurableSet fun x hx => (e x hx).eq_of_nhds
  refine ⟨g,ca.mul c,ka.mul_right,tsupport_mul_subset_left.trans (sa.trans inter_subset_left),
    fun x => mul_nonneg (v x).1 (pf x).le,i.symm ▸ h,?_,?_⟩
  · have j : (∫ x in thickening r D, g x) = ∫ x, g x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [show g x = a x * f x from rfl,
        image_eq_zero_of_notMem_tsupport (fun h => hx (sa h).2),zero_mul]
    rw [← j,i]
    apply le_trans _ m.le
    exact integral_mono ((ca.mul c).continuous.integrable_of_hasCompactSupport
      ka.mul_right).integrableOn ((c.continuous.continuousOn.integrableOn_compact
      d.cthickening).mono_set (thickening_subset_cthickening _ _))
      (fun x => mul_le_of_le_one_left (pf x).le (v x).2)
  intro x hx Y
  have hd := (((innerSL ℝ X).hasFDerivAt (x:=x)).const_mul k).exp
  rw [(e x hx).fderiv_eq,(e x hx).eq_of_nhds]
  exact DFunLike.congr_fun hd.fderiv Y

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
