/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableEnergy

/-! # Field exposure controlled by the actual particle-seconds and slab energy -/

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

theorem total_zero (reg : Cuts.Regular D) (m : MeasurableSet A) (y : SI.System W) (i : Fin 4) :
    total D y A i 0 = ∫ z, number y i z ∂slab D A := by
  have j := pull_integral reg m y i (F:=fun _ => 1) measurable_const (fun _ => zero_le_one)
  simpa only [total,pull,weighted,keep,↓reduceIte,one_mul] using j

theorem density_norm (reg : Cuts.Regular D) (m : MeasurableSet A)
    (y : SI.System W) (i : Fin 4)
    (n : ∀ᵐ z ∂slab D A, number y i z ≤ N) :
    L2 D A (number y i) ≤ Real.sqrt (N * total D y A i 0) := by
  have := finite_slab reg A
  have l := number_lp reg A y i
  have k := l.integrable (by norm_num)
  have b := (memLp_two_iff_integrable_sq l.aestronglyMeasurable).mp l
  rw [L2,total_zero reg m,← integral_const_mul]
  apply Real.sqrt_le_sqrt
  apply integral_mono_ae b (k.const_mul N)
  filter_upwards [n] with z h
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right h (number_nonneg _ _ _)

def fieldIntegral (B : Space → Space) (ℓ : ℝ) (D : Set Space)
    (y : SI.System W) (A : Set Space) :=
  ∫ z, fieldSquare B ℓ y A z ∂slab D A

theorem forceRoot_norm (B : Space → Space) (ℓ : ℝ) (D : Set Space)
    (y : SI.System W) (A : Set Space) (V : ℝ) :
    L2 D A (forceRoot B ℓ y A V) =
      Real.sqrt (speedFactor V * fieldIntegral B ℓ D y A) := by
  simp only [L2,forceRoot_sq,integral_const_mul,fieldIntegral]

theorem exposure_energy (reg : Cuts.Regular D) (m : IsClosed A)
    (y : SI.System W) (i : Fin 4) (c : ContinuousOn (fun x : Space => B (ℓ⁻¹ • x)) A)
    (n : ∀ᵐ z ∂slab D A, number y i z ≤ N)
    (v : ∀ᵐ s ∂occupied D y i 0 10, s.2.1 ∈ A → ‖SI.speed i s.2.2‖ ≤ V) :
    exposure B ℓ D y A i ≤ Real.sqrt (speedFactor V * fieldIntegral B ℓ D y A) *
      Real.sqrt (N * total D y A i 0) := by
  have f : Measurable (forceRoot B ℓ y A V) :=
    ((fieldSquare_meas y m.measurableSet c).const_mul _).sqrt
  rw [← forceRoot_norm]
  exact (exposure_le reg m y i c f (fun _ => Real.sqrt_nonneg _) (forceRoot_lp reg m y c V)
    (v.mono fun s a j => forceRoot_cap B ℓ y i s j (a j))).trans
    (mul_le_mul_of_nonneg_left (density_norm reg m.measurableSet y i n) (L2_nonneg _ _ _))

end Occupation.Variable

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
