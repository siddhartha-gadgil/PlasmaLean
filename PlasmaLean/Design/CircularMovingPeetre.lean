/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import PlasmaLean.Design.CircularMovingTraceEquilibrium

/-! # The compact remainder estimate for a shape derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Metric Filter Topology

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {L : X →L[ℝ] Y} {K : X →L[ℝ] Z} {C : ℝ}

/-- The joint map remembers the original norm and has closed image. -/
theorem peetre_embedding (est : ∀ x, ‖x‖ ≤ C * (‖L x‖ + ‖K x‖)) :
    IsClosedEmbedding (L.prod K) := by
  refine (AddMonoidHomClass.antilipschitz_of_bound (L.prod K)
    (K := ⟨2*|C|,by positivity⟩) ?_).isClosedEmbedding (L.prod K).uniformContinuous
  intro x
  change ‖x‖ ≤ 2 * |C| * ‖(L x,K x)‖
  rw [Prod.norm_def]
  refine (est x).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_)
  have h := add_le_add (le_max_left ‖L x‖ ‖K x‖) (le_max_right ‖L x‖ ‖K x‖)
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg C)).trans (le_of_eq (by ring))

theorem peetre_ker (compact : IsCompactOperator K)
    (est : ∀ x, ‖x‖ ≤ C * (‖L x‖ + ‖K x‖)) : FiniteDimensional ℝ L.ker := by
  obtain ⟨S,cs,sub⟩ := compact.image_closedBall_subset_compact 1
  have cl := (peetre_embedding est).comp (L.ker.isClosedEmbedding_subtype L.isClosed_ker)
  apply FiniteDimensional.of_isCompact_closedBall₀ ℝ one_pos
  refine (cl.isCompact_preimage ((isCompact_singleton (x := (0:Y))).prod cs)).of_isClosed_subset
    isClosed_closedBall ?_
  intro x hx
  exact ⟨x.property,sub ⟨x,by simpa using hx,rfl⟩⟩

/-- When the kernel vanishes the compact remainder can be discarded. -/
theorem peetre_injective (compact : IsCompactOperator K)
    (est : ∀ x, ‖x‖ ≤ C * (‖L x‖ + ‖K x‖)) (inj : Function.Injective L) :
    ∃ c, AntilipschitzWith c L := by
  rw [antilipschitzWith_iff_exists_mul_le_norm]
  by_contra! h
  obtain ⟨φ,_,pos,lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have bad (n : ℕ) : ∃ x : X, ‖x‖ = 1 ∧ ‖L x‖ < φ n := by
    obtain ⟨x,hx⟩ := h _ (pos n)
    have nz : x ≠ 0 := by rintro rfl; simp at hx
    have p := norm_pos_iff.mpr nz
    refine ⟨‖x‖⁻¹ • x,?_,?_⟩
    · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ p.ne']
    rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_lt_iff₀ p,mul_comm]
    exact hx
  choose x unit small using bad
  have lo : Tendsto (L ∘ x) atTop (𝓝 0) := squeeze_zero_norm (fun n => (small n).le) lim
  obtain ⟨S,cs,sub⟩ := compact.image_closedBall_subset_compact 1
  obtain ⟨z,_,σ,mono,lk⟩ := cs.tendsto_subseq (x := K ∘ x)
    (fun n => sub ⟨x n,by simp [unit],rfl⟩)
  have eq : Tendsto ((L.prod K) ∘ (x ∘ σ)) atTop (𝓝 (0,z)) :=
    (lo.comp mono.tendsto_atTop).prodMk_nhds lk
  have emb := peetre_embedding est
  obtain ⟨w,hw⟩ := emb.isClosed_range.mem_of_tendsto eq
    (Eventually.of_forall fun n => mem_range_self (f := L.prod K) (x (σ n)))
  have ew := inj (show L w = L 0 by rw [map_zero]; exact congrArg Prod.fst hw)
  rw [← hw] at eq
  have n := (emb.tendsto_nhds_iff.mpr eq).norm
  simp only [Function.comp_apply,unit,ew,norm_zero] at n
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds n)

/-- Peetre's lemma. Only the domain has to be complete. -/
theorem peetre (compact : IsCompactOperator K)
    (est : ∀ x, ‖x‖ ≤ C * (‖L x‖ + ‖K x‖)) :
    FiniteDimensional ℝ L.ker ∧ IsClosed (Set.range L) := by
  have fd := peetre_ker compact est
  refine ⟨fd,?_⟩
  obtain ⟨P,hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional L.ker
  let A := L.comp P.ker.subtypeL
  let T := K.comp P.ker.subtypeL
  have inj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro x hx
    let k : L.ker := ⟨x,hx⟩
    have e : k = 0 := (hp k).symm.trans x.property
    exact Subtype.ext (congrArg (fun y : L.ker => (y : X)) e)
  have same : Set.range L = Set.range A := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      have h : x - (P x : X) ∈ P.ker := by
        change P (x - (P x : X)) = 0
        rw [map_sub,hp,sub_self]
      refine ⟨⟨_,h⟩,?_⟩
      change L (x - (P x : X)) = L x
      rw [map_sub,show L (P x) = 0 from (P x).property,sub_zero]
    · rintro ⟨x,rfl⟩
      exact ⟨x,rfl⟩
  have ct : IsCompactOperator T := compact.comp_clm P.ker.subtypeL
  let : CompleteSpace P.ker := P.isClosed_ker.completeSpace_coe
  obtain ⟨_,ha⟩ := peetre_injective (C := C) ct (fun x => est x) inj
  rw [same]
  exact ha.isClosed_range A.uniformContinuous

end PlasmaLean.Circular.CoilControl
