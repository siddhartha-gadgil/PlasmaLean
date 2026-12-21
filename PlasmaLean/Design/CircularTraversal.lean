/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith

/-! # Last passage through the collar before magnetic surface contact -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Lorentz

open Set

/-- A local differential estimate for the corrected distance. No derivatives
or continuation of the correction outside the collar are required. -/
structure Collar (r g : ℝ → ℝ) (H η D : ℝ) : Prop where
  close : ∀ t ∈ Icc 0 H, r t ∈ Icc 0 (5*η) → |g t - r t| ≤ η
  rate : ∀ t ∈ Icc 0 H, r t ∈ Icc 0 (5*η) →
    DifferentiableAt ℝ g t ∧ |deriv g t| ≤ D

/-- First contact forces a whole interval of residence in the collar. -/
theorem traversal {r g : ℝ → ℝ} {H η D : ℝ} (pe : 0 < η)
    (cr : Continuous r) (cg : Collar r g H η D) (start : 5*η < r 0)
    (hit : ∃ t ∈ Icc 0 H, r t ≤ 0) :
    ∃ a b : ℝ, 0 ≤ a ∧ b ≤ H ∧ 3*η ≤ D*(b-a) ∧
      ∀ t ∈ Icc a b, r t ∈ Icc 0 (5*η) := by
  obtain ⟨t,ht,h⟩ := hit
  have compact (u c : ℝ) : IsCompact (Icc (0:ℝ) u ∩ r ⁻¹' {c}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage cr)
  obtain ⟨t₀,it,rt⟩ := intermediate_value_Icc' ht.1 cr.continuousOn
    (show (0:ℝ) ∈ Icc (r t) (r 0) from ⟨h,by linarith⟩)
  obtain ⟨b,least⟩ := (compact t 0).exists_isLeast ⟨t₀,it,rt⟩
  have hb := least.1.1
  have rb : r b = 0 := least.1.2
  obtain ⟨u,iu,ru⟩ := intermediate_value_Icc' hb.1 cr.continuousOn
    (show 5*η ∈ Icc (r b) (r 0) from ⟨by linarith,start.le⟩)
  obtain ⟨a,last⟩ := (compact b (5*η)).exists_isGreatest ⟨u,iu,ru⟩
  have ha := last.1.1
  have ra : r a = 5*η := last.1.2
  have ab : a < b := lt_of_le_of_ne ha.2 fun eq => by rw [eq,rb] at ra; linarith
  have bh := hb.2.trans ht.2
  have sub : Icc a b ⊆ Icc (0:ℝ) H := Icc_subset_Icc ha.1 bh
  have strip (x : ℝ) (hx : x ∈ Icc a b) : r x ∈ Icc 0 (5*η) := by
    constructor
    · by_contra! low
      obtain ⟨y,hy,ry⟩ := intermediate_value_Icc' (sub hx).1 cr.continuousOn
        (show (0:ℝ) ∈ Icc (r x) (r 0) from ⟨low.le, by linarith⟩)
      have by' := least.2 (show y ∈ Icc (0:ℝ) t ∩ r ⁻¹' {0} from
        ⟨⟨hy.1,hy.2.trans (hx.2.trans hb.2)⟩,ry⟩)
      rw [le_antisymm hx.2 (by'.trans hy.2),rb] at low
      exact lt_irrefl _ low
    · by_contra! high
      obtain ⟨y,hy,ry⟩ := intermediate_value_Icc' hx.2 cr.continuousOn
        (show 5*η ∈ Icc (r b) (r x) from ⟨by linarith,high.le⟩)
      have ya := last.2 (show y ∈ Icc (0:ℝ) b ∩ r ⁻¹' {5*η} from
        ⟨⟨(sub hx).1.trans hy.1,hy.2⟩,ry⟩)
      rw [le_antisymm (hy.1.trans ya) hx.1,ra] at high
      exact lt_irrefl _ high
  refine ⟨a,b,ha.1,bh,?_,strip⟩
  have rate (x : ℝ) (hx : x ∈ Icc a b) := cg.rate x (sub hx) (strip x hx)
  obtain ⟨x,hx,slope⟩ := exists_deriv_eq_slope g ab
    (fun x h => (rate x h).1.continuousAt.continuousWithinAt)
    (fun x h => (rate x (Ioo_subset_Icc_self h)).1.differentiableWithinAt)
  have lower := (abs_le.mp (rate x (Ioo_subset_Icc_self hx)).2).1
  rw [slope,le_div_iff₀ (sub_pos.mpr ab)] at lower
  have close (x : ℝ) (hx : x ∈ Icc a b) := abs_le.mp (cg.close x (sub hx) (strip x hx))
  linarith only [lower,ra,rb,(close a (left_mem_Icc.mpr ab.le)).1,
    (close b (right_mem_Icc.mpr ab.le)).2]

end PlasmaLean.Circular.Lorentz
