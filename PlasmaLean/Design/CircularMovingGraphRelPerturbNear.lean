/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelLaunchTori

/-! # Relative perturbations of a plasma launch in a prescribed spatial set -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Perturb
open Fields Set Filter Topology Metric MeasureTheory
open Bath.Burn.Rel Flight Flight.Species Mild

/-- The perturbation is relative to the unmodified launch. It cannot create
particles in a previously empty phase cell or change data outside `D`. -/
def Near (D : Set Space) (δ : ℝ) (w w' : Total) : Prop :=
  ∀ᵐ z ∂ν, |w' z - w z| ≤ δ * |w z| ∧ (z.1 ∉ D → w' z = w z)

namespace Near

theorem refl (D : Set Space) (w : Total) {δ : ℝ} (h : 0 ≤ δ) : Near D δ w w :=
  Eventually.of_forall fun z => ⟨by simpa using mul_nonneg h (abs_nonneg (w z)),fun _ => rfl⟩

variable {D E : Set Space} {w w' : Total} {δ η : ℝ}

theorem zero_ae (h : Near D 0 w w') : ⇑w' =ᵐ[ν] ⇑w := by
  filter_upwards [h] with z a
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using a.1))

theorem zero (h : Near D 0 w w') : w' = w := Lp.ext h.zero_ae

theorem mono (h : Near D δ w w') (i : D ⊆ E) (b : δ ≤ η) : Near E η w w' := by
  filter_upwards [h] with z a
  exact ⟨a.1.trans (mul_le_mul_of_nonneg_right b (abs_nonneg _)),fun x => a.2 (mt (@i _) x)⟩

theorem outside (h : Near D δ w w') :
    ∀ᵐ z ∂ν, z.1 ∉ D → w' z = w z := Filter.Eventually.mono h fun _ a => a.2

theorem vacant (h : Near D δ w w') : ∀ᵐ z ∂ν, w z = 0 → w' z = 0 := by
  filter_upwards [h] with z a n
  simpa [n] using a.1

theorem unchanged (h : Near D δ w w') (m : MeasurableSet E) (d : Disjoint E D) :
    ⇑w' =ᵐ[ν.restrict (E ×ˢ univ)] ⇑w := by
  filter_upwards [ae_restrict_of_ae h.outside,
    ae_restrict_mem (m.prod MeasurableSet.univ)] with z a hz
  exact a (disjoint_left.mp d hz.1)

end Near

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Perturb
