/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockReduce

/-! # Finite consistency of ordered one-time marginals -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Clock
open scoped Interval
open Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}


abbrev Family := Time → Test →ₗ[ℝ] ℝ

structure Ordered (K : Set (ℝ × Space)) (m : Family) : Prop where
  compact : IsCompact K
  nonempty : K.Nonempty
  positive : ∀ t, ∀ f : Test, (∀ x ∈ K, 0 ≤ f x) → 0 ≤ m t f
  growing : ∀ s t, s ≤ t → ∀ f : Test, Growing f → m s f ≤ m t f

variable {m : Family}

theorem Ordered.mono (a : Ordered K m) (t : Time) {f g : Test}
    (h : ∀ x ∈ K, f x ≤ g x) : m t f ≤ m t g := by
  simpa using a.positive t (g-f) (fun x hx => sub_nonneg.mpr (h x hx))

theorem Ordered.strict (a : Ordered K m) (S : Finset Time) (f : Time → Test)
    (h : ∀ γ : ↥(paths K), 0 < ∑ i ∈ S, f i (γ.val i)) : 0 ≤ ∑ i ∈ S, m i (f i) := by
  induction S using Finset.induction_on_max generalizing f with
  | empty => simp
  | insert t S above ih =>
    have n : t ∉ S := fun k => (above _ k).false
    simp only [Finset.sum_insert n] at h ⊢
    by_cases j : S.Nonempty
    · let s := S.max' j
      have hs : s ∈ S := Finset.max'_mem S j
      obtain ⟨v,vg,vl,future⟩ := reduce a.compact a.nonempty S
        (fun i hi => Finset.le_max' _ i hi) (above s hs) f (f t)
        (fun γ => by simpa only [add_comm] using h γ)
      have k := ih (fun i => f i + if i = s then v else 0) (by
        intro γ
        have pay (i : Time) : (if i = s then v else 0) (γ.val i) =
            if i = s then v (γ.val i) else 0 := by split <;> rfl
        simpa only [add_apply,pay,Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left hs]
          using future γ)
      have e := a.growing s t (above _ hs).le v vg
      have l := a.mono t vl
      simp only [map_add,apply_ite (m _) _ _ _,map_zero,Finset.sum_add_distrib,
        Finset.sum_ite_eq',ite_eq_left hs] at k
      linarith
    rw [Finset.not_nonempty_iff_eq_empty.mp j] at h ⊢
    simp only [Finset.sum_empty,add_zero] at h ⊢
    exact a.positive t _ (fun _ hx => (h ⟨_,constant hx⟩).le)

theorem Ordered.dual (a : Ordered K m) (S : Finset Time) (f : Time → Test)
    (h : ∀ γ : ↥(paths K), 0 ≤ ∑ i ∈ S, f i (γ.val i)) : 0 ≤ ∑ i ∈ S, m i (f i) := by
  by_cases e : S.Nonempty
  · have w (r : ℝ) (p : 0 < r) : 0 ≤ ∑ i ∈ S, m i (f i) + r * ∑ i ∈ S, m i 1 := by
      have k := a.strict S (fun i => f i + r • (1:Test)) (by
        intro γ
        simp only [add_apply,smul_apply,one_apply,
          smul_eq_mul,mul_one,Finset.sum_add_distrib]
        exact add_pos_of_nonneg_of_pos (h γ) (Finset.sum_pos (fun _ _ => p) e))
      simpa only [map_add,map_smul,smul_eq_mul,Finset.sum_add_distrib,Finset.mul_sum] using k
    have c : Continuous (fun r : ℝ => ∑ i ∈ S, m i (f i) + r * ∑ i ∈ S, m i 1) := by fun_prop
    have p : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
    simpa using ge_of_tendsto (c.continuousWithinAt (x:=0) (s:=Ioi 0))
      (p.mono w)
  simp [Finset.not_nonempty_iff_eq_empty.mp e]

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
