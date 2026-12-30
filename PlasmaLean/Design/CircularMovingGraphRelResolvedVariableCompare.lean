/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableClosed

/-! # Converting the integrated force error to spacetime L² -/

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

/-- Pointwise control of the force per charge is only needed on
states sampled by the occupation measure inside the strip. -/
theorem exposure_le (reg : Cuts.Regular D) (m : IsClosed A)
    (y : SI.System W) (i : Fin 4) (c : ContinuousOn (fun x : Space => B (ℓ⁻¹ • x)) A)
    (f : Measurable F) (n : ∀ z, 0 ≤ F z) (k : MemLp F 2 (slab D A))
    (w : ∀ᵐ s ∂occupied D y i 0 10, s.2.1 ∈ A →
      ‖Magnetic.mismatch B ℓ y i s‖ ≤ F (s.1,s.2.1)) :
    exposure B ℓ D y A i ≤ L2 D A F * L2 D A (number y i) := by
  refine le_trans ?_ (holder reg y i n k)
  rw [← pull_integral reg m.measurableSet y i f n]
  apply integral_mono_ae (closed_mismatch reg m y i c)
    (pull_int reg m.measurableSet y i f n (k.integrable_mul (number_lp reg A y i)))
  filter_upwards [w] with s b
  by_cases h : s.2.1 ∈ A
  · simp only [pull,keep,h,↓reduceIte]
    exact b h
  simp [pull,keep,h]

theorem exposure_l2 (reg : Cuts.Regular D) (m : IsClosed A) (y : SI.System W) (i : Fin 4)
    (c : ContinuousOn (fun x : Space => B (ℓ⁻¹ • x)) A) :
    exposure B ℓ D y A i ≤ L2 D A (error B ℓ y A) * L2 D A (number y i) :=
  exposure_le reg m y i c (error_meas y m.measurableSet c) (error_nonneg _ _ _ _)
    (closed_error_lp reg m y c) (ae_of_all _ (mismatch_le B ℓ y i))

theorem localized_closed (reg : Cuts.Regular D) (m : IsClosed A) (i : Fin 4)
    (p : Gross.Tree.Kinetic.Process D y i P) (l : u ∈ tests y i)
    (pa : 0 < a)
    (j : ∀ᵐ z ∂P, z ∈ E →
      ∃ t ∈ Icc (z first).1 (z last).1 ∩ I, u.1 (travel z t) ≤ a)
    (b : ∀ᵐ s ∂occupied D y i 0 10,
      Maximal.collarCost y i u a s ≤ charge B ℓ y A i b₀ b₁ b₂ b₃ s)
    (q : 0 ≤ b₃) (c : ContinuousOn (fun x : Space => B (ℓ⁻¹ • x)) A) :
    P.real E ≤ (incoming D y i 0 10).real {s | u.1 s < 4*a} +
      (b₀ * total D y A i 0 + b₁ * total D y A i 1 + b₂ * total D y A i 2 +
        b₃ * (L2 D A (error B ℓ y A) * L2 D A (number y i))) :=
  (localized reg m.measurableSet i p l pa j b (closed_mismatch reg m y i c)).trans
    (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (exposure_l2 reg m y i c) q)))

end Occupation.Variable

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
