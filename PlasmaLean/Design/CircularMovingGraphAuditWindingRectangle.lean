/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditWindingClose
public import PlasmaLean.Design.CircularCauchyOperator

/-! # Reduction of the angle strip to a compact rectangle -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace WindingAudit

variable {s C L M E : ℝ} {l l₀ : Labels}

def cell (s : ℝ) : Set ℂ :=
  {x : ℂ | x.re ∈ Icc 0 (2*π) ∧ x.im ∈ Icc (-(s/2)) (s/2)}

theorem cell_compact (s : ℝ) : IsCompact (cell s) :=
  Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.2
    (isCompact_Icc.prod isCompact_Icc)

theorem cell_strip (hs : 0 < s) : cell s ×ˢ cell s ⊆ strip s := by
  intro z hz
  exact ⟨(abs_le.mpr hz.1.2).trans_lt (half_lt_self hs),
    (abs_le.mpr hz.2.2).trans_lt (half_lt_self hs)⟩

theorem reduce {v : Angular}
    (pa : ∀ x y : ℂ, (x,y) ∈ strip s → v (x+2*π,y) = v (x,y))
    (pu : ∀ x y : ℂ, (x,y) ∈ strip s → v (x,y+2*π) = v (x,y))
    (bd : ∀ z ∈ cell s ×ˢ cell s, ‖v z‖ ≤ C) :
    ∀ z ∈ strip (s/2), ‖v z‖ ≤ C := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  have hs : 0 < s := by linarith [abs_nonneg x.im]
  have sub (x : ℂ) (hx : |x.im| < s/2) :
      ∃ n : ℤ, x - n • (2*(π:ℂ)) ∈ cell s := by
    obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x.re 0
    refine ⟨n,?_,?_⟩
    · simpa [zsmul_eq_mul] using Ico_subset_Icc_self hn
    · simpa [zsmul_eq_mul] using abs_le.mp hx.le
  obtain ⟨m,hm⟩ := sub x hx
  obtain ⟨n,hn⟩ := sub y hy
  let f := (strip s).indicator v
  have a : Function.Periodic (fun t => f (t,y)) (2*(π:ℂ)) := by
    intro t
    have e : (t+2*π,y) ∈ strip s ↔ (t,y) ∈ strip s := by simp [strip]
    by_cases h : (t,y) ∈ strip s
    · exact (indicator_of_mem (e.mpr h) _).trans ((pa _ _ h).trans (indicator_of_mem h _).symm)
    exact (indicator_of_notMem (mt e.mp h) _).trans (indicator_of_notMem h _).symm
  let w := x-m • (2*(π:ℂ))
  have b : Function.Periodic (fun t => f (w,t)) (2*(π:ℂ)) := by
    intro t
    have e : (w,t+2*π) ∈ strip s ↔ (w,t) ∈ strip s := by simp [strip]
    by_cases h : (w,t) ∈ strip s
    · exact (indicator_of_mem (e.mpr h) _).trans ((pu _ _ h).trans (indicator_of_mem h _).symm)
    exact (indicator_of_notMem (mt e.mp h) _).trans (indicator_of_notMem h _).symm
  have e : f (w,y-n • (2*(π:ℂ))) = f (x,y) :=
    ((b.zsmul n).sub_eq y).trans ((a.zsmul m).sub_eq x)
  have k : (w,y-n • (2*(π:ℂ))) ∈ cell s ×ˢ cell s := ⟨hm,hn⟩
  have j : (x,y) ∈ strip s := smaller (half_le_self hs.le) ⟨hx,hy⟩
  unfold f at e
  rw [indicator_of_mem (cell_strip hs k),indicator_of_mem j] at e
  rw [← e]
  exact bd _ k

end WindingAudit
end PlasmaLean.Circular.CoilControl.Newton
