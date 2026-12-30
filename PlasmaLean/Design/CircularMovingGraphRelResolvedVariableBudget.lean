/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableArea

/-! # From the finite-device field budgets to the contact estimate -/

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

open MeteredRun
variable {T H : Set Space} {K L J : ℝ} {f g : Space → Space}

def energyBudget (K L J : ℝ) :=
  K + SI.light^2 * (Real.sqrt L + Real.sqrt J)^2

theorem square_slice (l : 0 < ℓ) (sub : A ∩ D ⊆ T) (y : SI.System W) {t : ℝ}
    (zero : y.E 0 = 0)
    (h : SquareBound T ℓ K (y.E t - y.E 0)) (u : SquareBound T ℓ L (y.B t - y.B 0))
    (b : SquareBound (A ∩ D) ℓ J (y.B 0 - reference B ℓ A)) :
    (∫ x in A ∩ D, fieldSquare B ℓ y A (t,x)) ≤ energyBudget K L J * ℓ^2 := by
  rw [zero,sub_zero] at h
  have e := area_restrict l h sub
  have q := area_add l (area_restrict l u sub) b
  rw [sub_add_sub_cancel] at q
  change (∫ x in A ∩ D, ‖y.E t x‖^2 + SI.light^2 * ‖(y.B t - reference B ℓ A) x‖^2) ≤ _
  rw [integral_add (area_int e) ((area_int q).const_mul _),integral_const_mul]
  exact (add_le_add (area_bound l e) (mul_le_mul_of_nonneg_left
    (area_bound l q) (sq_nonneg SI.light))).trans_eq (by unfold energyBudget; ring)

theorem field_budget (reg : Cuts.Regular D) (m : IsClosed A)
    (l : 0 < ℓ) (sub : A ∩ D ⊆ T) (y : SI.System W)
    (c : ContinuousOn (fun x : Space => B (ℓ⁻¹ • x)) A) (zero : y.E 0 = 0)
    (h : ∀ t ∈ I, SquareBound T ℓ K (y.E t - y.E 0))
    (u : ∀ t ∈ I, SquareBound T ℓ L (y.B t - y.B 0))
    (b : SquareBound (A ∩ D) ℓ J (y.B 0 - reference B ℓ A)) :
    fieldIntegral B ℓ D y A ≤ 10 * energyBudget K L J * ℓ^2 := by
  have a := square_int reg m y c
  unfold slab at a
  unfold fieldIntegral slab
  rw [integral_prod _ a]
  refine le_trans (integral_mono_ae a.integral_prod_left (integrable_const (energyBudget K L J*ℓ^2))
    ((ae_restrict_mem measurableSet_Icc).mono fun t p => square_slice l sub y zero (h t p) (u t p) b)) ?_
  rw [setIntegral_const,smul_eq_mul,I,Real.volume_real_Icc]
  norm_num
  exact (mul_assoc ..).ge

theorem exposure_budget (reg : Cuts.Regular D) (m : IsClosed A) (l : 0 < ℓ)
    (sub : A ∩ D ⊆ T) (y : SI.System W) (i : Fin 4)
    (c : ContinuousOn (fun x : Space => B (ℓ⁻¹ • x)) A) (zero : y.E 0 = 0)
    (h : ∀ t ∈ I, SquareBound T ℓ K (y.E t - y.E 0))
    (u : ∀ t ∈ I, SquareBound T ℓ L (y.B t - y.B 0))
    (b : SquareBound (A ∩ D) ℓ J (y.B 0 - reference B ℓ A))
    (n : ∀ᵐ z ∂slab D A, number y i z ≤ N)
    (v : ∀ᵐ s ∂occupied D y i 0 10, s.2.1 ∈ A → ‖SI.speed i s.2.2‖ ≤ V) :
    exposure B ℓ D y A i ≤
      ℓ * Real.sqrt (10 * speedFactor V * energyBudget K L J) *
        Real.sqrt (N * total D y A i 0) := by
  refine (exposure_energy reg m y i c n v).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have p : 0 ≤ speedFactor V := by unfold speedFactor; positivity
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (field_budget reg m l sub y c zero h u b) p)).trans_eq ?_
  rw [show speedFactor V * (10 * energyBudget K L J * ℓ^2) =
      ℓ^2 * (10 * speedFactor V * energyBudget K L J) by ring,
    Real.sqrt_mul (sq_nonneg ℓ),Real.sqrt_sq l.le]

end Occupation.Variable

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
