/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCoincidentZero

/-! # Selecting common scales from the density-one total jump set -/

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

theorem sixth_selection {T : Set ℝ}
    (dense : Tendsto (fun h => (volume (T ∩ Ioc 0 h)).toReal / h) (𝓝[>] 0) (𝓝 1))
    {k : ℝ} (pk : 0 < k) {A : ℝ → Prop} (ok : ∀ᶠ v in 𝓝[>] (0:ℝ), A v) :
    ∃ v : ℝ, 0 < v ∧ A v ∧ k*(v^2)^3 ∈ T := by
  obtain ⟨r,pr,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ok
  change 0 < r at pr
  have cut : ∀ᶠ h : ℝ in 𝓝[>] 0, h < k*(r^2)^3 :=
    (eventually_lt_nhds (by positivity : (0:ℝ) < k*(r^2)^3)).filter_mono nhdsWithin_le_nhds
  obtain ⟨h,hh,hv⟩ := (cut.and (dense.eventually (lt_mem_nhds zero_lt_one))).exists
  have ne : (T ∩ Ioc 0 h).Nonempty := by
    by_contra hn
    simp [Set.not_nonempty_iff_eq_empty.mp hn] at hv
  obtain ⟨t,ht,pt,le⟩ := ne
  have inside : t ∈ Ioo (k*((0:ℝ)^2)^3) (k*(r^2)^3) := ⟨by simpa using pt,le.trans_lt hh⟩
  obtain ⟨v,hv,e⟩ := intermediate_value_Ioo pr.le
    (f := fun v : ℝ => k*(v^2)^3) (by fun_prop) inside
  exact ⟨v,hv.1,sub hv,by rw [← e] at ht; exact ht⟩

theorem joint_scale {μ P Q S C τ K : ℝ} (pm : 0 < μ) (pq : Q < P)
    (pt : 0 < τ) (M : ℝ) :
    let k := (P-S)/(P-Q)
    ∀ᶠ v : ℝ in 𝓝[>] 0, K*(k*(v^2)^3) < (v^2)^2/2 ∧
      ∃ L : ℝ, 0 < L ∧ M < L ∧ L^2*(v^2)^3 = μ*(P-Q) ∧ L^2*(k*(v^2)^3) = μ*(P-S) ∧
      ∀ b : ℝ, b ≠ 0 → |b| < C*(v^2)^2 → |L*(2*π*b)/μ| ∈ Ioo 0 τ := by
  intro k
  have tiny : ∀ᶠ v : ℝ in 𝓝[>] 0, K*k*v^2 < 1/2 :=
    (show Continuous (fun v : ℝ => K*k*v^2) by fun_prop).continuousWithinAt.tendsto.eventually
      (gt_mem_nhds (by norm_num : K*k*(0:ℝ)^2 < 1/2))
  filter_upwards [tiny,current_scale (C := C) pm pq pt M,self_mem_nhdsWithin] with v h scale pv
  change 0 < v at pv
  obtain ⟨L,pl,ml,e,ok⟩ := scale
  refine ⟨?_,L,pl,ml,e,?_,ok⟩
  · linarith [mul_lt_mul_of_pos_right h (by positivity : 0 < (v^2)^2)]
  · rw [mul_left_comm,e]
    unfold k
    have nz := (sub_pos.mpr pq).ne'
    field_simp

end Stress

end PlasmaLean.Circular.Construction.Flow
