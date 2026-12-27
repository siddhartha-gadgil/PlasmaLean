/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallExceptional
public import PlasmaLean.Design.CircularMovingGraphMovedTrace

/-! # Small volume lifts on moved pressure faces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric

/-- A null closed set admits cutoffs that preserve the whole trace but make
the volume mass of a compact field arbitrarily small. -/
theorem small_cutoff {S : Set Space} (cs : IsClosed S) (zs : volume S = 0)
    {A : Space → Space} (ca : ContDiff ℝ 1 A) (ka : HasCompactSupport A)
    {ε : ℝ} (pe : 0 < ε) :
    ∃ B : Space → Space, ContDiff ℝ 1 B ∧ HasCompactSupport B ∧
      tsupport B ⊆ tsupport A ∧ EqOn B A S ∧ (∫ x, ‖B x‖^2) < ε := by
  let r := fun n : ℕ => 1/((n:ℝ)+1)
  have tr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose χ c b s one using fun n => exists_contDiff_support_eq_eq_one_iff (n := 1)
    (isOpen_thickening (δ := r n)) cs (self_subset_thickening (by unfold r; positivity) S)
  let B (n : ℕ) := χ n • A
  have cb (n) : ContDiff ℝ 1 (B n) :=
    (show ContDiff ℝ 1 (χ n) by simpa using c n).smul ca
  have dom : Integrable (fun x => ‖A x‖^2) := by
    exact (memLp_two_iff_integrable_sq_norm ca.continuous.aestronglyMeasurable).mp
      (ca.continuous.memLp_of_hasCompactSupport ka)
  have lim : Tendsto (fun n => ∫ x, ‖B n x‖^2) atTop (𝓝 0) := by
    have null : ∀ᵐ x ∂volume, x ∉ S := by
      rw [ae_iff]
      simp only [not_not]
      exact zs
    have aux : Tendsto (fun n => ∫ x, ‖B n x‖^2) atTop (𝓝 (∫ _x : Space, (0:ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖A x‖^2)
        (fun n => ((cb n).continuous.norm.pow 2).aestronglyMeasurable) dom ?_ ?_
      · intro n
        filter_upwards with x
        have m := b n (mem_range_self x)
        change ‖‖χ n x • A x‖^2‖ ≤ ‖A x‖^2
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        apply pow_le_pow_left₀ (norm_nonneg _)
        rw [norm_smul,Real.norm_of_nonneg m.1]
        exact mul_le_of_le_one_left (norm_nonneg _) m.2
      filter_upwards [null] with x hx
      obtain ⟨δ,pδ,ball⟩ := Metric.isOpen_iff.mp cs.isOpen_compl x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tr.eventually (gt_mem_nhds pδ)] with n hn
      have z : χ n x = 0 := by
        by_contra ne
        have h : x ∈ Function.support (χ n) := ne
        rw [s] at h
        obtain ⟨y,hy,d⟩ := mem_thickening_iff.mp h
        exact ball (mem_ball.mpr ((dist_comm y x).trans_lt (d.trans hn))) hy
      simp [B,z]
    simpa using aux
  obtain ⟨n,hn⟩ := (lim.eventually (gt_mem_nhds pe)).exists
  refine ⟨B n,cb n,ka.smul_left,closure_mono ?_,?_,hn⟩
  · intro x hx
    contrapose hx
    simp only [Function.mem_support,not_ne_iff] at hx ⊢
    simp [B,hx]
  intro x hx
  simp [B,(one n x).mp hx]

/-- The collar lifting can avoid any disjoint closed set and have arbitrarily
small squared L² norm. No uniform bound on its derivatives is asserted. -/
theorem RegularMove.small_lift {Ψ : Space ≃ₜ Space} (reg : RegularMove Ψ) (i : CurvedFace)
    {u : Plane → Space} (c : ContDiff ℝ 1 u)
    (per : ∀ p q, i.toTestFace.map p = i.toTestFace.map q → u p = u q)
    {K : Set Space} (ck : IsClosed K) (off : Disjoint K (range (movedPoint Ψ i)))
    {ε : ℝ} (pe : 0 < ε) :
    ∃ A : Space → Space, ContDiff ℝ 1 A ∧ HasCompactSupport A ∧ Disjoint K (tsupport A) ∧
      (∀ q, A (movedPoint Ψ i q) = u q) ∧ (∫ x, ‖A x‖^2) < ε := by
  have cl : IsClosed (range (movedPoint Ψ i)) := by
    change IsClosed (range (Ψ ∘ i.toTestFace.map))
    rw [range_comp]
    exact (i.emb.periodicTorus.isCompact_range_torusMap.image Ψ.continuous).isClosed
  have null := graph_range_null ((reg.point_smooth i).differentiable (by norm_num))
  obtain ⟨A,ca,ka,da,eq⟩ := reg.trace i (n := 1) (by norm_num) c per ck off
  obtain ⟨B,cb,kb,sub,e,small⟩ := small_cutoff cl null ca ka pe
  exact ⟨B,cb,kb,da.mono_right sub,fun q => (e (mem_range_self q)).trans (eq q),small⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
