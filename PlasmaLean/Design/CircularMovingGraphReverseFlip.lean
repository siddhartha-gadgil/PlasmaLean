/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphReverseFlow
public import PlasmaLean.Design.CircularMovingGraphPulseDilation

/-! # Velocity reversal of Liouville ensembles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Liouville
open Set MeasureTheory Lorentz Fields

/-- Pack Euclidean position and velocity into the six Liouville coordinates. -/
def phase (x u : Space) : Phase := ![x 0,x 1,x 2,u 0,u 1,u 2]

/-- Reverse velocity at fixed position. -/
def flipVelocity (z : Phase) : Phase := ![z 0,z 1,z 2,-z 3,-z 4,-z 5]

@[simp] theorem position_phase (x u : Space) :
    WithLp.toLp 2 (position (phase x u)) = x := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem velocity_phase (x u : Space) :
    WithLp.toLp 2 (velocity (phase x u)) = u := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem phase_split (z : Phase) :
    phase (WithLp.toLp 2 (position z)) (WithLp.toLp 2 (velocity z)) = z := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem flip_phase (x u : Space) : flipVelocity (phase x u) = phase x (-u) := rfl

@[simp] theorem flip_flip (z : Phase) : flipVelocity (flipVelocity z) = z := by
  funext i
  fin_cases i <;> simp [flipVelocity]

@[simp] theorem position_flip (z : Phase) : position (flipVelocity z) = position z := rfl

@[simp] theorem velocity_flip (z : Phase) : velocity (flipVelocity z) = -velocity z := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem speed_flip (z : Phase) : speedSq (flipVelocity z) = speedSq z := by
  simp [speedSq,flipVelocity]

def flipLinear : Phase →ₗ[ℝ] Phase where
  toFun := flipVelocity
  map_add' := by
    intro x y
    funext i
    fin_cases i <;> simp [flipVelocity,add_comm]
  map_smul' := by
    intro c x
    funext i
    fin_cases i <;> simp [flipVelocity]

theorem flip_continuous : Continuous flipVelocity := flipLinear.continuous_of_finiteDimensional

theorem flip_volume : MeasurePreserving flipVelocity volume volume := by
  have eq : flipLinear.comp flipLinear = LinearMap.id := LinearMap.ext flip_flip
  have sq := congrArg LinearMap.det eq
  rw [LinearMap.det_comp,LinearMap.det_id] at sq
  have ab : |LinearMap.det flipLinear| = 1 := by
    nlinarith [sq_abs (LinearMap.det flipLinear),abs_nonneg (LinearMap.det flipLinear)]
  have ne := abs_pos.mp (ab.symm ▸ zero_lt_one : 0 < |LinearMap.det flipLinear|)
  refine ⟨flip_continuous.measurable,?_⟩
  change Measure.map flipLinear volume = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume ne,abs_inv,ab,inv_one,
    ENNReal.ofReal_one,one_smul]

theorem flip_preserves {w : ℝ → ENNReal} (hw : Measurable w) :
    MeasurePreserving flipVelocity (ensemble w) (ensemble w) := by
  have mp := flip_volume
  have weight : Measurable (w ∘ speedSq) := hw.comp
    (show Continuous speedSq by unfold speedSq; fun_prop).measurable
  refine ⟨mp.measurable,?_⟩
  unfold ensemble
  ext s hs
  rw [Measure.map_apply mp.measurable hs, withDensity_apply _ (mp.measurable hs),
    withDensity_apply _ hs, ← (mp.restrict_preimage hs).map_eq]
  rw [lintegral_map weight mp.measurable]
  simp only [Function.comp_apply,speed_flip]

end PlasmaLean.Circular.Liouville
