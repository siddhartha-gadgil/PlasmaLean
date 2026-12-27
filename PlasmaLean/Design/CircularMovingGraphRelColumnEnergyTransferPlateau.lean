/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnEnergyTransferUniform

/-! # A common compact plateau for the two momentum arguments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Energy

open Change.Harmonic

variable {α η h R ε : ℝ} {W : Y × Y → ℝ} {U χ : Y → ℝ} {u v : ℝ → ℝ}

variable {Z : ℝ}

/-- If the unprimed point lies in the test region, a kernel of radius
at most one only needs the cutoff plateau extended by one on the outer
boundaries and down to the kernel radius on the inner boundary. -/
theorem pair_plateau (p : 0 < η) (s : η ≤ 1)
    (g : ∀ y : Y, |y.1| ≤ Z+1 → η ≤ ‖y.2‖ → ‖y.2‖ ≤ R+1 → χ y = 1)
    {x : Y × Y} (l : |x.1.1| ≤ Z) (m : 2*η < ‖x.1.2‖) (n : ‖x.1.2‖ ≤ R)
    (a : rectangle η η (x.2-x.1) ≠ 0) : χ x.1 = 1 ∧ χ x.2 = 1 := by
  have f : ‖x.2-x.1‖ < η := lt_of_not_ge (fun h => a (productKernel_off p h))
  have y : |x.2.1-x.1.1| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le (x.2-x.1)).trans (f.le.trans s)
  have r : |‖x.2.2‖-‖x.1.2‖| ≤ η :=
    (abs_norm_sub_norm_le _ _).trans ((norm_snd_le (x.2-x.1)).trans f.le)
  refine ⟨g _ (by linarith) (by linarith) (by linarith),g _ ?_ ?_ ?_⟩
  · have j : |x.2.1| ≤ |x.2.1-x.1.1| + |x.1.1| := by
      simpa only [sub_add_cancel] using abs_add_le (x.2.1-x.1.1) x.1.1
    linarith
  · linarith [(abs_le.mp r).1]
  linarith [(abs_le.mp r).2]

/-- Only the unprimed position and radius have to be controlled by the
two-point test. This gives the weight hypothesis and simultaneously
localizes both variables to the one-point commutator region. -/
theorem second_of_center (p : 0 < η) (s : η ≤ 1)
    (g : ∀ y : Y, |y.1| ≤ Z+1 → η ≤ ‖y.2‖ → ‖y.2‖ ≤ R+1 → χ y = 1)
    (n : ∀ x, 0 ≤ W x)
    (b : ∀ x, W x ≤ 2 * beta x.1.1 * v ‖x.1.2‖ * rectangle η η (x.2-x.1))
    (l : ∀ x, W x ≠ 0 → |x.1.1| ≤ Z ∧ 2*η < ‖x.1.2‖ ∧ ‖x.1.2‖ ≤ R) :
    SecondWeight η χ v W ∧ tsupport W ⊆ tsupport χ ×ˢ tsupport χ := by
  have h (x : Y × Y) (m : W x ≠ 0) : χ x.1 = 1 ∧ χ x.2 = 1 := by
    have o := b x
    obtain ⟨x₀,x₁,x₂⟩ := l _ m
    apply pair_plateau p s g x₀ x₁ x₂
    intro a
    rw [a,mul_zero] at o
    exact m (le_antisymm o (n x))
  refine ⟨⟨n,b,fun x m => ⟨(l _ m).2.1,(h _ m).2⟩⟩,?_⟩
  apply closure_minimal _ ((isClosed_tsupport χ).prod (isClosed_tsupport χ))
  intro x m
  exact ⟨subset_tsupport _ ((h x m).1.trans_ne one_ne_zero),
    subset_tsupport _ ((h x m).2.trans_ne one_ne_zero)⟩

end Energy
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
