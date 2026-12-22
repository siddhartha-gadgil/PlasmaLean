/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSlabPeriods
public import PlasmaLean.Design.CircularWallPullForm

/-! # Periodic primitive and angular parts of a closed shell test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open Filter Topology

open scoped ComplexConjugate

open MeasureTheory


theorem ClosedTest.split {D : Set Space} {Y : Space → Space} (c : ClosedTest D Y)
    {Q : BoxPoint → Space} (cq : ContDiff ℝ 1 Q) (ang : Angles Q)
    (sub : MapsTo Q (cutBox 1) D) :
    ∃ (u : BoxPoint → ℝ) (b k : ℝ), Angles u ∧ (∀ p ∈ cutBox 1, ContDiffAt ℝ 1 u p) ∧
      ∀ p ∈ cutBox 1, ∀ w : BoxPoint, inner ℝ (Y (Q p)) (fderiv ℝ Q p w) =
        fderiv ℝ u p w + (b*w.2.1 + k*w.2.2) := by
  obtain ⟨U,op,inc,cy,cl⟩ := c
  obtain ⟨d,pd,mem⟩ := slab_near op cq.continuous ang (fun _ h => inc (sub h))
  have test : ClosedTest U Y := ⟨U,op,Subset.rfl,cy,cl⟩
  obtain ⟨A,pa,ca,loc,eq⟩ := test.pull_form cq ang mem
  have z : (0 : BoxPoint) ∈ slab d := ⟨⟨neg_lt_zero.mpr pd,add_pos one_pos pd⟩,trivial⟩
  let f := radialIntegral A 1
  have df : ∀ p ∈ slab d, HasFDerivAt f (A p) p :=
    radial_exact (isOpen_slab d) (convex_slab d) z ca loc
  have cf : ContDiffOn ℝ 1 f (slab d) := by
    rw [← zero_add (1 : WithTop ℕ∞),contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_slab d)]
    refine ⟨fun p hp => (df p hp).differentiableAt.differentiableWithinAt,by simp,?_⟩
    exact contDiffOn_zero.mpr (ca.congr fun p hp => (df p hp).fderiv)
  obtain ⟨b,k,per⟩ := slab_periods pd pa df
  let L : BoxPoint →L[ℝ] ℝ :=
    (b • ContinuousLinearMap.fst ℝ ℝ ℝ + k • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ Plane)
  have val (q : BoxPoint) : L q = b*q.2.1+k*q.2.2 := rfl
  let u := (slab d).indicator (f - ⇑L)
  have near (p) (hp : p ∈ cutBox 1) : u =ᶠ[𝓝 p] f - ⇑L := by
    filter_upwards [(isOpen_slab d).mem_nhds (cutBox_sub_slab pd hp)] with q hq
    exact indicator_of_mem hq _
  refine ⟨u,b,k,?_,?_,?_⟩
  · constructor <;> intro r a v <;> by_cases hr : r ∈ Ioo (-d) (1+d)
    · have h := (per (r,a,v) ⟨hr,trivial⟩).1
      simp [u,slab,hr,val,h]
      ring
    · simp [u,slab,hr]
    · have h := (per (r,a,v) ⟨hr,trivial⟩).2
      simp [u,slab,hr,val,h]
      ring
    · simp [u,slab,hr]
  · intro p hp
    exact ((cf.sub L.contDiff.contDiffOn).contDiffAt
      ((isOpen_slab d).mem_nhds (cutBox_sub_slab pd hp))).congr_of_eventuallyEq (near p hp)
  · intro p hp w
    have du := ((df p (cutBox_sub_slab pd hp)).sub L.hasFDerivAt).congr_of_eventuallyEq (near p hp)
    rw [← eq,du.fderiv,sub_apply,val,sub_add_cancel]

end PlasmaLean.Circular.Construction.Flow.Persist
