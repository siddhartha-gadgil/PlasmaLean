/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphPulseCurrent
public import PlasmaLean.Design.CircularCartesianPressure

/-! # Transport of the complete coil installation under dilation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl

open Set Fields MeasureTheory Metric

/-- All winding data for the same positive scale. Each current grows
linearly with the device dimensions while its density falls inversely. -/
theorem mounts_dilate {N : ℕ} (m : Fin N → Mount) {L ρ : ℝ} {K : Set Space}
    (pl : 0 < L) (pr : 0 < ρ) (ok : ∀ i, LoopOK K (m i).line)
    (clear : ∀ i, (m i).Clear K ρ)
    (sep : Pairwise (fun i j => Disjoint ((m i).tube ρ) ((m j).tube ρ)))
    {amps : Fin N → ℝ} (nz : amps ≠ 0)
    (pv : 0 < volume (Function.support (totalCurrent m ρ amps))) (μ : ℝ) :
    let M := fun i => (m i).dilate pl
    let S := (fun x => L • x) '' K
    let I := fun i => L * amps i
    (∀ i, LoopOK S (M i).line) ∧ (∀ i, (M i).Clear S (L*ρ)) ∧
    Pairwise (fun i j => Disjoint ((M i).tube (L*ρ)) ((M j).tube (L*ρ))) ∧
    (∀ i, (∫ p in closedBall (0 : DiskPoint) (L*ρ), (M i).density (L*ρ) (I i) p) = I i) ∧
    I ≠ 0 ∧ totalCurrent M (L*ρ) I ≠ 0 ∧
    0 < volume (Function.support (totalCurrent M (L*ρ) I)) ∧
    BoundedWinding μ (totalCurrent M (L*ρ) I) ∧
    (⋃ i, (M i).tube (L*ρ)) = (fun x => L • x) '' (⋃ i, (m i).tube ρ) ∧
    totalCurrent M (L*ρ) I = fun x => L⁻¹ • totalCurrent m ρ amps (L⁻¹ • x) := by
  intro M S I
  have eq := totalCurrent_dilate m pl (fun i => (clear i).2.1) amps
  have pos : 0 < volume (Function.support (totalCurrent M (L*ρ) I)) := by
    have supp : Function.support (totalCurrent M (L*ρ) I) =
        (L⁻¹ • ·) ⁻¹' Function.support (totalCurrent m ρ amps) := by
      change Function.support (totalCurrent (fun i => (m i).dilate pl) (L*ρ) (fun i => L*amps i)) = _
      rw [eq]
      ext x
      simp [Function.mem_support,pl.ne']
    rw [supp,Measure.addHaar_preimage_smul _ (inv_ne_zero pl.ne')]
    exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' pv.ne')
  refine ⟨fun i => (m i).loop_dilate pl (ok i),fun i => (m i).clear_dilate pl (clear i),
    ?_,?_,smul_ne_zero pl.ne' nz,?_,pos,bounded_winding M (fun i => (m i).clear_dilate pl (clear i)) μ I,?_,eq⟩
  · intro i j ne
    simp only [M,Mount.tube_dilate _ pl pr]
    exact disjoint_dilate pl (sep ne)
  · intro i
    exact (M i).winding_cut (I i) (mul_pos pl pr) (mul_lt_mul_of_pos_left (clear i).2.1 pl)
  · intro z
    rw [z] at pos
    simp at pos
  · simp only [M,Mount.tube_dilate _ pl pr,image_iUnion]

end PlasmaLean.Circular.CoilControl
