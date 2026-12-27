/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphConeStep

/-! # Logarithmic comparison on a finite pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Cone
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

variable {g b : ℝ → ℝ} {T : ℝ}

private theorem close_step {u r : ℝ} (pr : r ≤ 1/2)
    (h : ∀ n, u + cutoff n ≤ cutoff n * exp (scale n * r)) : u ≤ 0 := by
  by_contra! pos
  have pl := log_pos (show (1:ℝ) < 2 by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_gt ((1-2*log u)/log 2)
  rw [div_lt_iff₀ pl] at hn
  have l := log_le_log pos ((le_add_of_nonneg_right (cutoff_pos n).le).trans (h n))
  rw [log_mul (cutoff_pos n).ne' (exp_pos _).ne',log_cutoff,log_exp] at l
  have g := mul_le_mul_of_nonneg_left pr (scale_pos n).le
  unfold scale at g l
  linarith

/-- Osgood comparison by scale-uniform Grönwall. On subintervals of
kernel mass at most one half the gain is at most exponential in half the
logarithm, so the dyadic seed still tends to zero. -/
theorem osgood (ig : IntegrableOn g (Icc 0 T)) (ib : IntegrableOn b (Icc 0 T))
    (pg : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ g s)
    (pb : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ b s)
    (diff : ∀ n, ∀ᵐ s ∂volume.restrict (Icc 0 T),
      g s ≤ (scale n*b s)*(accum g s + cutoff n)) :
    ∀ t ∈ Icc 0 T, accum g t = 0 := by
  have base : ∀ f : ℝ → ℝ, accum f 0 = 0 := fun _ => by simp [accum]
  have go (n : ℕ) : ∀ t ∈ Icc 0 T, accum b t < (n:ℝ)/2 → accum g t = 0 := by
    induction n with
    | zero =>
      intro t ht h
      have l := accum_mono ib pb (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
      rw [base] at l
      simp at h
      linarith
    | succ n ih =>
      intro t ht h
      push_cast at h
      have l := accum_mono ig pg (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
      rw [base] at l
      apply le_antisymm _ l
      by_cases small : accum b t ≤ 1/2
      · exact close_step small (small_step ig ib pb diff le_rfl ht.1 ht.2 (base g))
      have c := (primitive (ht.1.trans ht.2) ib).mono (Icc_subset_Icc_right ht.2)
      obtain ⟨a,ha,ea⟩ := intermediate_value_Icc ht.1 c
        (show accum b t - 1/2 ∈ Icc (accum b 0) (accum b t) from
          ⟨by rw [base]; linarith,by linarith⟩)
      have zero := ih a ⟨ha.1,ha.2.trans ht.2⟩ (by linarith)
      apply close_step _ (small_step ig ib pb diff ha.1 ha.2 ht.2 zero)
      linarith [step ib ha.1 ha.2 ht.2]
  intro t ht
  obtain ⟨n,h⟩ := exists_nat_gt (2*accum b t)
  exact go n t ht (by linarith)

end PlasmaLean.Circular.Construction.Flow.Persist.Cone
