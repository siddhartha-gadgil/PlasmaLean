/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableMoving

/-! # A force envelope from the squared electromagnetic error and a local speed cap -/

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

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure

namespace Occupation.Variable
open Gross.Tree.Kinetic Orbit
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {ℓ a b₀ b₁ b₂ b₃ : ℝ}
    {u : Gross.Transition.Jet Gross.Tree.Kinetic.State} {P : Measure Book}
    {E : Set Book} {s : Gross.Tree.Kinetic.State}

variable {F : ℝ × Space → ℝ}

variable {V N : ℝ}

/-- Electric and magnetic contributions in squared electric-field
units. Multiplication by half the vacuum permittivity gives the energy
density of the field difference. -/
def fieldSquare (B : Space → Space) (ℓ : ℝ) (y : SI.System W)
    (A : Set Space) (z : ℝ × Space) :=
  ‖y.E z.1 z.2‖^2 + SI.light^2 * ‖y.B z.1 z.2 - reference B ℓ A z.2‖^2

def speedFactor (V : ℝ) := 1 + (V/SI.light)^2

def forceRoot (B : Space → Space) (ℓ : ℝ) (y : SI.System W)
    (A : Set Space) (V : ℝ) (z : ℝ × Space) :=
  Real.sqrt (speedFactor V * fieldSquare B ℓ y A z)

theorem fieldSquare_meas (y : SI.System W) (m : MeasurableSet A)
    (c : ContinuousOn (fun x : Space => B (ℓ⁻¹ • x)) A) :
    Measurable (fieldSquare B ℓ y A) :=
  ((electric y).meas.norm.pow_const 2).add
    ((((magnetic y).meas.sub ((reference_meas m c).comp measurable_snd)).norm.pow_const 2).const_mul _)

theorem square_int (reg : Cuts.Regular D) (m : IsClosed A)
    (y : SI.System W) (c : ContinuousOn (fun x : Space => B (ℓ⁻¹ • x)) A) :
    Integrable (fieldSquare B ℓ y A) (slab D A) := by
  have h := closed_error_lp reg m y c
  refine ((memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h).mono'
    (fieldSquare_meas y m.measurableSet c).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [fieldSquare,error,Real.norm_of_nonneg (by positivity)]
  nlinarith only [mul_nonneg (norm_nonneg (y.E z.1 z.2))
    (mul_nonneg light_pos.le (norm_nonneg (y.B z.1 z.2 - reference B ℓ A z.2)))]

theorem forceRoot_sq (B : Space → Space) (ℓ : ℝ) (y : SI.System W)
    (A : Set Space) (V : ℝ) (z : ℝ × Space) :
    forceRoot B ℓ y A V z ^ 2 = speedFactor V * fieldSquare B ℓ y A z :=
  Real.sq_sqrt (by unfold speedFactor fieldSquare; positivity)

theorem forceRoot_lp (reg : Cuts.Regular D) (m : IsClosed A) (y : SI.System W)
    (c : ContinuousOn (fun x : Space => B (ℓ⁻¹ • x)) A) (V : ℝ) :
    MemLp (forceRoot B ℓ y A V) 2 (slab D A) := by
  have f : Measurable (forceRoot B ℓ y A V) :=
    ((fieldSquare_meas y m.measurableSet c).const_mul _).sqrt
  apply (memLp_two_iff_integrable_sq f.aestronglyMeasurable).mpr
  simp only [forceRoot_sq]
  exact (square_int reg m y c).const_mul _

theorem speed_square (e b V : ℝ) :
    (e + V*b)^2 ≤ speedFactor V * (e^2 + SI.light^2 * b^2) := by
  have t : speedFactor V * (e^2 + SI.light^2 * b^2) =
      (e + V*b)^2 + (V/SI.light * e - SI.light * b)^2 := by
    have := light_pos
    unfold speedFactor
    field_simp
    ring
  exact t.symm ▸ le_add_of_nonneg_right (sq_nonneg _)

theorem forceRoot_cap (B : Space → Space) (ℓ : ℝ) (y : SI.System W) (i : Fin 4)
    (s : Gross.Tree.Kinetic.State) (j : s.2.1 ∈ A) (v : ‖SI.speed i s.2.2‖ ≤ V) :
    ‖Magnetic.mismatch B ℓ y i s‖ ≤ forceRoot B ℓ y A V (s.1,s.2.1) := by
  simp only [Magnetic.mismatch,forceRoot,fieldSquare,reference,indicator_of_mem j]
  refine le_trans ((norm_add_le _ _).trans <| add_le_add le_rfl <|
    (norm_cross_le _ _).trans (mul_le_mul_of_nonneg_right v (norm_nonneg _))) ?_
  exact Real.le_sqrt_of_sq_le (speed_square _ _ _)

end Occupation.Variable

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
