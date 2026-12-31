/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastOccupyLocal

/-! # Absorbing the phase error at the square of the relaxation scale -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Occupy
open scoped Pointwise
open WallDiffusion

variable {A B D U : Set Space} {i : Fin 4} {t K : ℝ} {n : Space}

/-- The integrated square on any rectangle cannot exceed the whole error budget. -/
theorem square {E : Species.Phase → ℝ} (a : Bound E η) (j : Fin 6) :
    (∫ q in U ×ˢ B, Angular.slot E j q ^ 2) ≤ η^2 := by
  have k := a.integral
  rw [slot_square a.mem] at k
  refine le_trans ?_ ((Finset.single_le_sum
    (f:=fun j => ∫ q, Angular.slot E j q ^2)
    (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j)).trans k)
  exact setIntegral_le_integral ((slot_mem a.mem j).integrable_sq)
    (ae_of_all _ fun _ => sq_nonneg _)

theorem rectangle {E : Species.Phase → ℝ} (a : MemLp E 2 Species.ν) (j : Fin 6)
    (u : volume U ≠ ⊤) (b : volume B ≠ ⊤) :
    IntegrableOn (Angular.slot E j) (U ×ˢ B) := by
  have : IsFiniteMeasure ((volume : Measure Point).restrict (U ×ˢ B)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ,Measure.volume_eq_prod,Measure.prod_prod]
    exact (ENNReal.mul_ne_top u b).lt_top
  exact ((slot_mem a j).restrict _).integrable (by norm_num)

/-- Integrated Young inequality. The factor J is fixed by the momentum band alone. -/
theorem absorb {E : Species.Phase → ℝ} (a : Bound E η) (j : Fin 6)
    (u : volume U ≠ ⊤) (b : volume B ≠ ⊤)
    {J : ℝ} (pj : 0 < J) (big : volume.real B ≤ 0.0002 * J)
    (small : η^2 * J ≤ 0.0002 * volume.real U) :
    -(0.0002 * volume.real U) ≤ ∫ q in U ×ˢ B, Angular.slot E j q := by
  have s : volume (U ×ˢ B) ≠ ⊤ := by
    rw [Measure.volume_eq_prod,Measure.prod_prod]
    exact ENNReal.mul_ne_top u b
  have v : volume.real (U ×ˢ B) = volume.real U * volume.real B := by
    rw [Measure.real,Measure.volume_eq_prod,Measure.prod_prod,ENNReal.toReal_mul]
    rfl
  have p := rectangle a.mem j u b
  have w := ((slot_mem a.mem j).integrable_sq).integrableOn (s:=U ×ˢ B)
  have h : 0 ≤ ∫ q in U ×ˢ B,
      1 + (2*J) * Angular.slot E j q + J^2 * Angular.slot E j q^2 := by
    apply integral_nonneg
    intro z
    change 0 ≤ 1 + 2 * J * Angular.slot E j z + J^2 * Angular.slot E j z^2
    nlinarith only [sq_nonneg (1 + J * Angular.slot E j z)]
  have c : IntegrableOn (fun q => (1:ℝ) + 2 * J * Angular.slot E j q) (U ×ˢ B) :=
    (integrableOn_const s).add (p.const_mul _)
  rw [integral_add c (w.const_mul _),
    integral_add (integrableOn_const s) (p.const_mul _),
    integral_const_mul,integral_const_mul,setIntegral_const,smul_eq_mul,mul_one,v] at h
  apply le_of_mul_le_mul_left _ pj
  linarith only [h,mul_le_mul_of_nonneg_left big (measureReal_nonneg (μ:=volume) (s:=U)),
    mul_le_mul_of_nonneg_left small pj.le,
    mul_le_mul_of_nonneg_left (square (U:=U) (B:=B) a j) (sq_nonneg J)]

end Occupy

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
