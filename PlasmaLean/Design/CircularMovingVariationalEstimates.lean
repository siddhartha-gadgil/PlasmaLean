/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPressureEnergy
public import PlasmaLean.Design.CircularMovingSequentialEnergy

/-! # Variational pressure estimates on the three curved domains -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Filter Topology Fields MeasureTheory Real Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Vacuum
open scoped RealInnerProductSpace
open Newton




variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {i o : CurvedFace}


variable [CompleteSpace X] [CompleteSpace Y]

theorem variational_estimates
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (L M : X →L[ℝ] Y)
    (h k : X → Label) (r s : Y → Label)
    (ch : ∀ x, Continuous (h x)) (ck : ∀ x, Continuous (k x))
    (scale : ℝ)
    (area : ∀ x y, B x y = scale * (weightedRow i (h x) (r y) + weightedRow o (k x) (s y)))
    (a : ∀ x, ShapeDerivative i o (h x) (k x))
    (rows : ∀ x, r (L x) = shapeRow i (h x) (a x).innerSide.Y (a x).shell.Y ∧
      s (L x) = shapeRow o (k x) (a x).shell.Y (a x).outside.Y)
    (shift : ∀ x, r (M x) = massShift i (h x) ∧ s (M x) = massShift o (k x))
    (ps : 0 < scale)
    (ph : ∀ x, Periodic (h x)) (pk : ∀ x, Periodic (k x))
    (faith : ∀ x, h x = 0 → k x = 0 → x = 0)
    (cr : ∀ y, Continuous (r y)) (cs : ∀ y, Continuous (s y))
    (sep : ∀ y, (∀ x, B x y = 0) → y = 0)
    (approx : M ∈ closure {F : X →L[ℝ] Y | FiniteDimensional ℝ F.range})
    (reg : ∀ y, EnergyRegular (pressureForm B L M) (fun x => B x y)) :
    PressureEstimates L B := by
  obtain ⟨symm,pos,bound⟩ := pressure_energy oi oo axis ci co nest B L M h k r s ch ck scale
    area a rows shift ps ph pk faith cr cs
  obtain ⟨H,n,d,c,J,inj,gram⟩ := gram_completion (pressureForm B L M) symm pos
  refine PressureEstimates.of_energy sep M approx J inj (σ := -1) (by norm_num) ?_ ?_ ?_
  · intro x z
    rw [← gram,pressureForm_apply]
    ring
  · intro y
    obtain ⟨C,pc,hc⟩ := bound y
    refine ⟨√C,fun x => ?_⟩
    have e := hc x
    rw [gram,real_inner_self_eq_norm_sq] at e
    rw [Real.norm_eq_abs]
    exact le_of_sq_le_sq (by rw [sq_abs,mul_pow,Real.sq_sqrt pc]; exact e) (by positivity)
  · intro y w cl hw
    exact (reg y).mem_range J gram cl hw

end PlasmaLean.Circular.CoilControl.SmoothBoundary
