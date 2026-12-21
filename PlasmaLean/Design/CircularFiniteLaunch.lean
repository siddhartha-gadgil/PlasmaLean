/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMaxwellian

/-! # Finiteness of Maxwellian launch measures over finite-volume sets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Liouville

open Set MeasureTheory

/-- Both particle and energy weights have finite mass on the full velocity
fiber over a finite-volume spatial launch set. -/
theorem finite_launch {β : ℝ} {U : Set Vec3} (hb : 0 < β) (energy : Bool)
    (mu : MeasurableSet U) (fu : volume U ≠ ⊤) :
    ensemble (weight β energy) (position ⁻¹' U) ≠ ⊤ := by
  let M := binMass (volume.real U) β
  have box (i : ℕ) := gaussian_box (w := weight β energy) i mu fu (envelope_nonneg β i)
    (fun _ hx => weight_le hb energy hx)
  have mass (i : ℕ) : (ensemble (weight β energy)).real
      (position ⁻¹' U ∩ speedBin i) ≤ M i := by
    simpa only [M, binMass, speedBin, speeds, mul_assoc] using (box i).2
  have pos (i : ℕ) := measureReal_nonneg.trans (mass i)
  have moment : Summable (fun i : ℕ => M i * ((i : ℝ)+1)^2) := by
    simpa only [M, binMass, mul_assoc] using (summable_envelope hb).mul_left (volume.real U)
  have bound (i : ℕ) : M i ≤ M i * ((i : ℝ)+1)^2 :=
    le_mul_of_one_le_right (pos i) (by nlinarith [Nat.cast_nonneg (α := ℝ) i])
  have sum := Summable.of_nonneg_of_le pos bound moment
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' i, M i)) ?_
  rw [ENNReal.ofReal_tsum_of_nonneg pos sum]
  have sub : position ⁻¹' U ⊆ ⋃ i, position ⁻¹' U ∩ speedBin i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (cover x)
    exact mem_iUnion.mpr ⟨i, hx, hi⟩
  refine (measure_mono sub).trans ((measure_iUnion_le _).trans ?_)
  apply tsum_le_tsum
  intro i
  exact (ENNReal.le_ofReal_iff_toReal_le (box i).1 (pos i)).mpr (mass i)

end PlasmaLean.Circular.Liouville
