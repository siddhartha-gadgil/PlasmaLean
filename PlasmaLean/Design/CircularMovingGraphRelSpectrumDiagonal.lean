/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumPatchBudget

/-! # Velocity moments on translated patches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime BoundedBox Channel)

/-- One subsequence simultaneously refines countably many extractions at infinity. -/
theorem nested_diagonal {P : ℕ → (ℕ → ℕ) → Prop}
    (sub : ∀ i, ∀ z : ℕ → ℕ, StrictMono z →
      ∃ r : ℕ → ℕ, StrictMono r ∧ P i (z ∘ r)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i, ∃ z : ℕ → ℕ,
      map s atTop ≤ map z atTop ∧ P i z := by
  choose r hr pr using sub
  let Z : ℕ → {z : ℕ → ℕ // StrictMono z} := Nat.rec ⟨id,strictMono_id⟩
    (fun i z => ⟨z.1 ∘ r i z.1 z.2,z.2.comp (hr i z.1 z.2)⟩)
  let s := fun i => (Z i).1 i
  have ms : StrictMono s := by
    apply strictMono_nat_of_lt_succ
    intro i
    exact (Z i).2 (lt_of_lt_of_le (Nat.lt_succ_self i)
      ((hr i (Z i).1 (Z i).2).id_le (i+1)))
  have nesting (i j : ℕ) (ij : i ≤ j) (n : ℕ) :
      ∃ m ≥ n, (Z j).1 n = (Z i).1 m := by
    induction j,ij using Nat.le_induction generalizing n with
    | base => exact ⟨n,le_rfl,rfl⟩
    | succ j _ ih =>
      obtain ⟨m,hm,e⟩ := ih (r j (Z j).1 (Z j).2 n)
      exact ⟨m,((hr j (Z j).1 (Z j).2).id_le n).trans hm,e⟩
  refine ⟨s,ms,fun i => ⟨(Z (i+1)).1,?_,pr i (Z i).1 (Z i).2⟩⟩
  intro A h
  obtain ⟨m,hm⟩ := eventually_atTop.1 (show ∀ᶠ n in atTop, (Z (i+1)).1 n ∈ A from h)
  change ∀ᶠ n in atTop, s n ∈ A
  filter_upwards [eventually_ge_atTop (i+1),eventually_ge_atTop m] with n ni nm
  obtain ⟨d,hd,e⟩ := nesting (i+1) n ni n
  exact (show s n = _ from e).symm ▸ hm d (nm.trans hd)

theorem windows {S : ℝ} (ps : 0 < S) :
    ∃ (K : ℕ → Set Spacetime) (d : ℕ → ℝ), (∀ n, IsCompact (K n)) ∧
      (∀ n, K n ⊆ slab (d n)) ∧ (∀ n, d n ∈ Ico 0 S) ∧
      ∀ x ∈ slab S, ∃ n, x ∈ K n := by
  let ε := fun n : ℕ => ((n:ℝ)+1)⁻¹
  have po (n : ℕ) : 0 < ε n := by unfold ε; positivity
  refine ⟨fun n => closedBall 0 (n:ℝ) ∩
      (fun x : Spacetime => x.fst) ⁻¹' Icc (ε n) (S - 2 * ε n),
      fun n => max 0 (S - ε n),
      fun n => (isCompact_closedBall _ _).inter_right
        (isClosed_Icc.preimage (WithLp.continuous_fst _ _ _)),?_,
      fun n => ⟨le_max_left _ _,max_lt ps (sub_lt_self _ (po n))⟩,?_⟩
  · intro n x hx
    exact ⟨(po n).trans_le hx.2.1,lt_of_lt_of_le
      (lt_of_le_of_lt hx.2.2 (by linarith [po n] : S - 2*ε n < S - ε n)) (le_max_right _ _)⟩
  intro x hx
  change 0 < x.fst ∧ x.fst < S at hx
  have h : Tendsto ε atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  obtain ⟨n,h₁,h₂,h₃⟩ := ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖)).and
    ((h.eventually (gt_mem_nhds hx.1)).and (h.eventually
      (gt_mem_nhds (show 0 < (S-x.fst)/2 by linarith))))).exists
  exact ⟨n,mem_closedBall_zero_iff.mpr h₁,h₂.le,by linarith⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
