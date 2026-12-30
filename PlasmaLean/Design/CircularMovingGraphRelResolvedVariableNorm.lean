/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableProject

/-! # A field mismatch estimate in the physical spacetime L² norm -/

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

def L2 (D A : Set Space) (F : ℝ × Space → ℝ) :=
  Real.sqrt (∫ z, (F z)^2 ∂slab D A)

theorem L2_nonneg (D A : Set Space) (F : ℝ × Space → ℝ) :
    0 ≤ L2 D A F := Real.sqrt_nonneg _

theorem holder (reg : Cuts.Regular D) (y : SI.System W) (i : Fin 4)
    (n : ∀ z, 0 ≤ F z) (k : MemLp F 2 (slab D A)) :
    (∫ z, F z * number y i z ∂slab D A) ≤ L2 D A F * L2 D A (number y i) := by
  have j : ENNReal.ofReal (2:ℝ) = 2 := by norm_num
  have l := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all (slab D A) n) (ae_of_all _ (number_nonneg y i))
    (by rw [j]; exact k) (by rw [j]; exact number_lp reg A y i)
  simpa only [L2,Real.sqrt_eq_rpow,Real.rpow_two] using l

theorem bound (reg : Cuts.Regular D) (m : MeasurableSet A) (i : Fin 4)
    (q : 0 ≤ b₃) (f : Measurable F) (n : ∀ z, 0 ≤ F z)
    (k : Integrable (fun z => F z * number y i z) (slab D A))
    (w : ∀ s : Gross.Tree.Kinetic.State, s.2.1 ∈ A →
      ‖Magnetic.mismatch B ℓ y i s‖ ≤ F (s.1,s.2.1))
    {g : Gross.Tree.Kinetic.State → ℝ}
    (l : Integrable g (occupied D y i 0 10))
    (b : ∀ᵐ s ∂occupied D y i 0 10, g s ≤ charge B ℓ y A i b₀ b₁ b₂ b₃ s) :
    (∫ s, g s ∂occupied D y i 0 10) ≤
      b₀ * total D y A i 0 + b₁ * total D y A i 1 + b₂ * total D y A i 2 +
      b₃ * ∫ z, F z * number y i z ∂slab D A := by
  rw [← pull_integral reg m y i f n]
  refine compare reg m i (pull_int reg m y i f n k) l ?_
  rw [charge_eq] at b
  filter_upwards [b] with s v
  refine v.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ q))
  by_cases j : s.2.1 ∈ A
  · simp only [pull,keep,j,↓reduceIte]
    exact w s j
  simp [pull,keep,j]

theorem norm_bound (reg : Cuts.Regular D) (m : MeasurableSet A) (i : Fin 4)
    (q : 0 ≤ b₃) (f : Measurable F) (n : ∀ z, 0 ≤ F z)
    (k : MemLp F 2 (slab D A))
    (w : ∀ s : Gross.Tree.Kinetic.State, s.2.1 ∈ A →
      ‖Magnetic.mismatch B ℓ y i s‖ ≤ F (s.1,s.2.1))
    {g : Gross.Tree.Kinetic.State → ℝ}
    (l : Integrable g (occupied D y i 0 10))
    (b : ∀ᵐ s ∂occupied D y i 0 10, g s ≤ charge B ℓ y A i b₀ b₁ b₂ b₃ s) :
    (∫ s, g s ∂occupied D y i 0 10) ≤
      b₀ * total D y A i 0 + b₁ * total D y A i 1 + b₂ * total D y A i 2 +
      b₃ * (L2 D A F * L2 D A (number y i)) :=
  (bound reg m i q f n (k.integrable_mul (number_lp reg A y i)) w l b).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (holder reg y i n k) q))

end Occupation.Variable

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
