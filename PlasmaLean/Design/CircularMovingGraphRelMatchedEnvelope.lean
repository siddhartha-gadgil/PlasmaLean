/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedPhysical

/-! # A common momentum ball and a phase bound for a modulated seed -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species

variable {q Rₘ l P : ℝ} {J : Space} {S : Space →ₗ[ℝ] Space}

structure Envelope (Rₘ C : ℝ) (f : Space → ℝ) : Prop where
  continuous : Continuous f
  support : tsupport f ⊆ closedBall (0 : Space) Rₘ
  value : ∀ p, f p ∈ Icc 0 C

variable {C C' R' : ℝ} {f : Space → ℝ}

theorem Envelope.compact (h : Envelope Rₘ C f) : HasCompactSupport f :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) h.support

theorem Envelope.mono (h : Envelope Rₘ C f) (r : Rₘ ≤ R') (e : C ≤ C') :
    Envelope R' C' f :=
  ⟨h.continuous,h.support.trans (closedBall_subset_closedBall r),
    fun x => ⟨(h.value x).1,(h.value x).2.trans e⟩⟩

theorem Seed.envelope (a : Seed) :
    ∃ Rₘ C : ℝ, 0 < Rₘ ∧ 0 < C ∧ Envelope Rₘ C a.packet.f := by
  obtain ⟨Rₘ,b⟩ := (isBounded_iff_subset_closedBall 0).mp a.packet.k.isBounded
  obtain ⟨C,g⟩ := a.packet.c.bounded_above_of_compact_support a.packet.k
  exact ⟨max 1 Rₘ,max 1 C,lt_max_of_lt_left zero_lt_one,lt_max_of_lt_left zero_lt_one,
    a.packet.c,b.trans (closedBall_subset_closedBall (le_max_right _ _)),
    fun x => ⟨a.packet.p _,(le_abs_self _).trans ((g x).trans (le_max_right _ _))⟩⟩

theorem Seed.modulate (a : Seed) (e : Envelope Rₘ C a.packet.f) (z : 0 ≤ C)
    (hl : 0 < l) {d N : ℝ} (hd : d ∈ Icc (0:ℝ) 1) (n : 0 ≤ N)
    {aD : Space} {c : Slots → ℝ} {b : Slots → Space}
    (u : ∀ x : Space, ‖x‖ ≤ Rₘ → shape N aD c b x ∈ Icc (N/2) (3*N/2)) :
    Envelope (l*Rₘ) (C * (3*N/2) / l^3)
      (Layer.density a.packet d l N aD c b) := by
  have s (p : Space) (h : a.packet.f (l⁻¹ • p) ≠ 0) : ‖l⁻¹ • p‖ ≤ Rₘ :=
    mem_closedBall_zero_iff.mp (e.support (subset_tsupport _ h))
  refine ⟨density_cont _ _ _ _ _ _ _,closure_minimal ?_ isClosed_closedBall,?_⟩
  · intro p hp
    have i : a.packet.f (l⁻¹ • p) ≠ 0 := fun h => hp (by simp [Layer.density,h])
    have k := s p i
    rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hl,inv_mul_le_iff₀ hl] at k
    exact mem_closedBall_zero_iff.mpr k
  intro p
  by_cases m : a.packet.f (l⁻¹ • p) = 0
  · simp only [Layer.density,m,mul_zero,zero_mul]
    exact ⟨le_rfl,by positivity⟩
  have b₀ := u _ (s p m)
  have i := a.packet.p (l⁻¹ • p)
  have j := hd.1
  have c₀ := (div_nonneg n zero_le_two).trans b₀.1
  refine ⟨mul_nonneg (by positivity) c₀,?_⟩
  apply (mul_le_mul (mul_le_mul
    (div_le_div_of_nonneg_right hd.2 (pow_pos hl 3).le)
    (e.value _).2 i (by positivity)) b₀.2 c₀ (by positivity)).trans_eq
  ring

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
