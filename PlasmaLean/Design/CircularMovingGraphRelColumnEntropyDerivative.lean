/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnEntropy

/-! # Differentiating the two-point entropy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Set Real
open scoped ContDiff
namespace Column.Change

variable {r : ℝ} (hr : 0 < r) (d : ℝ)
include hr

theorem phi_smooth : ContDiffAt ℝ ∞ (Function.uncurry phi) (r,d) := by
  apply ContDiffAt.sqrt (f := fun x : ℝ × ℝ => x.2^2 + (x.1⁻¹)^2)
  · exact (contDiffAt_snd.pow 2).add ((contDiffAt_fst.inv hr.ne').pow 2)
  dsimp
  positivity

theorem n_smooth : ContDiffAt ℝ ∞ (Function.uncurry n) (r,d) :=
  contDiffAt_snd.div (phi_smooth hr d) (phi_pos hr d).ne'

theorem m_smooth : ContDiffAt ℝ ∞ (Function.uncurry m) (r,d) :=
  (contDiffAt_fst.inv hr.ne').div (phi_smooth hr d) (phi_pos hr d).ne'

theorem phi_d : HasDerivAt (phi r) (n r d) d := by
  convert (((hasDerivAt_id' d).pow 2).add_const ((r⁻¹)^2)).sqrt (by simp only [Pi.pow_apply]; positivity) using 1 <;> try rfl
  simp only [Pi.pow_apply]
  unfold n phi
  ring

theorem phi_r : HasDerivAt (fun s => phi s d) (-m r d / r^2) r := by
  convert ((((hasDerivAt_id' r).inv hr.ne').pow 2).const_add (d^2)).sqrt (by simp only [Pi.pow_apply,Pi.inv_apply]; positivity) using 1 <;> try rfl
  simp only [Pi.pow_apply,Pi.inv_apply]
  unfold m phi
  ring_nf

theorem n_d : HasDerivAt (n r) (curvature r d) d := by
  have p := phi_pos hr d
  convert (hasDerivAt_id' d).div (phi_d hr d) p.ne' using 1 <;> try rfl
  unfold curvature n m
  field_simp
  nlinarith [phi_sq r d,inv_pow r 2,show r^2 * (r⁻¹)^2 = 1 by field_simp]

theorem m_d : HasDerivAt (m r) (dm r d) d := by
  have p := phi_pos hr d
  convert (hasDerivAt_const d r⁻¹).div (phi_d hr d) p.ne' using 1 <;> try rfl
  unfold dm m n
  field_simp
  ring

theorem n_r : HasDerivAt (fun s => n s d) (n r d * m r d ^ 2 / r) r := by
  have p := phi_pos hr d
  convert (hasDerivAt_const r d).div (phi_r hr d) p.ne' using 1 <;> try rfl
  unfold m n
  field_simp
  ring

theorem m_r : HasDerivAt (fun s => m s d) (-m r d * n r d ^ 2 / r) r := by
  have p := phi_pos hr d
  convert ((hasDerivAt_id' r).inv hr.ne').div (phi_r hr d) p.ne' using 1 <;> try rfl
  unfold m n
  simp only [Pi.inv_apply]
  field_simp
  rw [phi_sq]
  field_simp
  ring

theorem curvature_eq : curvature r d = (r⁻¹)^2 / phi r d ^ 3 := by
  have p := phi_pos hr d
  unfold curvature m
  field_simp

theorem dm_eq : dm r d = -d / (r * phi r d ^ 3) := by
  have p := phi_pos hr d
  unfold dm m n
  field_simp

end Column.Change
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
