/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularPhaseContact
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Liouville
open Set MeasureTheory
theorem volume_split : MeasurePreserving (fun x : Phase => (position x, velocity x))
    volume volume := by
  have mp := (volume_measurePreserving_sumPiEquivProdPi
    (fun _ : Fin 3 ⊕ Fin 3 => ℝ)).comp
    (volume_preserving_arrowCongr' (finSumFinEquiv (m := 3) (n := 3)).symm
      (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume))
  convert mp using 1
  funext x
  apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

theorem gaussian_box {w : ℝ → ENNReal} {U : Set Vec3} {W : ℝ} (n : ℕ)
    (mu : MeasurableSet U) (fu : volume U ≠ ⊤) (pw : 0 ≤ W)
    (bound : ∀ x ∈ Icc ((n:ℝ)^2) (((n:ℝ)+1)^2), w x ≤ ENNReal.ofReal W) :
    ensemble w (position ⁻¹' U ∩ speedSq ⁻¹' Icc ((n:ℝ)^2) (((n:ℝ)+1)^2)) ≠ ⊤ ∧
    (ensemble w).real (position ⁻¹' U ∩ speedSq ⁻¹' Icc ((n:ℝ)^2) (((n:ℝ)+1)^2)) ≤
      volume.real U * (2*((n:ℝ)+1))^3 * W := by
  let b : ℝ := n+1
  let cube : Set Vec3 := Icc (fun _ => -b) (fun _ => b)
  let S := position ⁻¹' U ∩ speedSq ⁻¹' Icc ((n:ℝ)^2) (((n:ℝ)+1)^2)
  have pc : 0 ≤ b := by unfold b; positivity
  have sub : S ⊆ (fun x : Phase => (position x, velocity x)) ⁻¹' (U ×ˢ cube) := by
    intro x hx
    refine ⟨hx.1,?_⟩
    have h : speedSq x ≤ b^2 := hx.2.2
    have e (i : Fin 3) : |velocity x i| ≤ b := by
      rw [← sq_le_sq₀ (abs_nonneg _) pc, sq_abs]
      apply le_trans _ h
      fin_cases i <;> norm_num [velocity,speedSq] <;> nlinarith
    exact ⟨fun i => (abs_le.mp (e i)).1,fun i => (abs_le.mp (e i)).2⟩
  have mc : MeasurableSet cube := measurableSet_Icc
  have sp : Measurable speedSq := by unfold speedSq; fun_prop
  have ms : MeasurableSet S :=
    (volume_split.measurable.fst mu).inter (sp measurableSet_Icc)
  have v : volume S ≤ volume U * (ENNReal.ofReal (2*b))^3 := by
    apply (measure_mono sub).trans
    rw [volume_split.measure_preimage (mu.prod mc).nullMeasurableSet]
    change (volume.prod volume) (U ×ˢ cube) ≤ _
    rw [Measure.prod_prod]
    unfold cube
    rw [Real.volume_Icc_pi]
    simp [sub_neg_eq_add, two_mul]
  have cap : ensemble w S ≤ ENNReal.ofReal W * (volume U * (ENNReal.ofReal (2*b))^3) := by
    unfold ensemble
    rw [withDensity_apply _ ms]
    apply (setLIntegral_mono' ms (g := fun _ => ENNReal.ofReal W)
      (fun x hx => bound _ hx.2)).trans
    rw [setLIntegral_const]
    exact mul_le_mul_right v _
  have finite : ENNReal.ofReal W * (volume U * (ENNReal.ofReal (2*b))^3) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top fu
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
  refine ⟨ne_top_of_le_ne_top finite cap, ?_⟩
  have r := ENNReal.toReal_mono finite cap
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal pw,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*b), mul_comm W] at r
  exact r

end PlasmaLean.Circular.Liouville
