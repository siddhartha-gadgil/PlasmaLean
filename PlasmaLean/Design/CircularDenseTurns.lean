/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPressureAE

/-! # Uniform forward hitting time on an irrational straight torus -/

public section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Real

open Function

private theorem turn_net {ι ε : ℝ} (irr : Irrational ι) (ep : 0 < ε) :
    ∃ N : ℕ, ∀ x : ℝ, ∃ j : ℕ, j ≤ N ∧ ∃ k : ℤ, |(j:ℝ)*(2*π*ι) - x - k • (2*π)| < ε := by
  let _ : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  let d := 2 * π * ι
  have hd : DenseRange (fun n : ℕ => n • (d : AddCircle (2 * π))) := by
    apply denseRange_zsmul_iff_nsmul.mp
    apply AddCircle.denseRange_zsmul_coe_iff.mpr
    simpa [d, two_pi_pos.ne'] using irr
  let U := (fun x : ℝ => (x : AddCircle (2*π))) '' Metric.ball 0 ε
  have op : IsOpen U := QuotientAddGroup.isOpenMap_coe _ Metric.isOpen_ball
  have zero : (0 : AddCircle (2*π)) ∈ U := ⟨0,Metric.mem_ball_self ep,rfl⟩
  let V := fun n : ℕ => {x : AddCircle (2*π) | n • (d : AddCircle (2*π)) - x ∈ U}
  have ov (n : ℕ) : IsOpen (V n) :=
    op.preimage ((continuous_const (y := n • (d : AddCircle (2*π)))).sub continuous_id)
  have cover : univ ⊆ ⋃ n, V n := by
    intro x _
    obtain ⟨n,hn⟩ := hd.exists_mem_open (op.preimage (continuous_id.sub (continuous_const (y := x))))
      ⟨x,by simpa using zero⟩
    exact mem_iUnion.mpr ⟨n,hn⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover V ov cover
  refine ⟨s.sup id,?_⟩
  intro x
  obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp (hs (mem_univ (x : AddCircle (2*π))))
  obtain ⟨y,hy,eq⟩ := h
  change (y : AddCircle (2*π)) = j • (d : AddCircle (2*π)) - (x : AddCircle (2*π)) at eq
  rw [← AddCircle.coe_nsmul,← AddCircle.coe_sub] at eq
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
    (QuotientAddGroup.eq_iff_sub_mem.mp eq.symm)
  refine ⟨j,Finset.le_sup (f := id) hj,k,?_⟩
  rw [nsmul_eq_mul] at hk
  change |(j:ℝ)*d - x - k • (2*π)| < ε
  rw [hk,sub_sub_cancel]
  simpa [Metric.mem_ball,Real.dist_eq] using hy

theorem dense_turns {ι ε : ℝ} (irr : Irrational ι) (ep : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ x y : ℝ × ℝ, ∃ s ∈ Set.Icc (0:ℝ) T, ∃ k n : ℤ,
      ‖(x+s • (ι,1)) - (y+(k • (2*π),n • (2*π)))‖ < ε := by
  obtain ⟨N,hN⟩ := turn_net irr ep
  refine ⟨2*π + N*(2*π),by positivity,?_⟩
  intro x y
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos (y.2-x.2) 0
  let u := y.2-x.2-m • (2*π)
  have hu : 0 ≤ u ∧ u < 2*π := by simpa [u] using hm
  obtain ⟨j,hj,k,hk⟩ := hN (y.1-x.1-u*ι)
  refine ⟨u+j*(2*π),⟨add_nonneg hu.1 (by positivity),add_le_add hu.2.le
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) two_pi_pos.le)⟩,k,(j:ℤ)-m,?_⟩
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,Real.norm_eq_abs,max_lt_iff]
  constructor
  · convert hk using 2
    ring
  · rw [sub_smul,natCast_zsmul,nsmul_eq_mul]
    unfold u
    ring_nf
    simpa using ep

end PlasmaLean.Circular.Construction.Flow
