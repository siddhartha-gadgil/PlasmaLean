/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockExtend

/-! # An order ideal for conditional coupling with integrable endpoint tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Interval

namespace Gross.Transition


/-- The test relation pairs a value at the starting point with a
possibly unbounded value at the arrival point. -/
abbrev Relation (X Y : Type) := Submodule ℝ ((X → ℝ) × (Y → ℝ))

/-- The order ideal of functions dominated by a single integrable
function of the second variable. Joint measurability is not needed
for positive extension on this space. -/
def envelope (X : Type) {Y : Type} [MeasurableSpace Y] (ν : Measure Y) :
    Submodule ℝ (X × Y → ℝ) where
  carrier := {u | ∃ b : Y → ℝ, Integrable b ν ∧ ∀ z : X × Y, |u z| ≤ b z.2}
  zero_mem' := ⟨0,integrable_zero _ _ _,fun _ => by simp⟩
  add_mem' := by
    rintro u v ⟨a,k,p⟩ ⟨b,l,q⟩
    exact ⟨a+b,k.add l,fun z => (abs_add_le _ _).trans (add_le_add (p z) (q z))⟩
  smul_mem' := by
    rintro c u ⟨a,k,p⟩
    refine ⟨fun y => |c| * a y,k.const_mul _,?_⟩
    intro z
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (p z) (abs_nonneg _)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

variable {R : Relation X Y}

def fee (X : Type) (b : Y → ℝ) (k : Integrable b ν) : envelope X ν :=
  ⟨fun z => b z.2,fun y => |b y|,k.abs,fun _ => le_rfl⟩

def weighted [CompactSpace X] (a : C(X,ℝ)) (g : Y → ℝ) (k : Integrable g ν) :
    envelope X ν := by
  refine ⟨fun z => a z.1 * g z.2,fun y => ‖a‖ * |g y|,k.abs.const_mul _,?_⟩
  intro z
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (by rw [← Real.norm_eq_abs]; exact a.norm_coe_le_norm _) (abs_nonneg _)

def lift [CompactSpace X] [CompactSpace Y] [IsFiniteMeasure ν] :
    C(X × Y,ℝ) →ₗ[ℝ] envelope X ν where
  toFun f := ⟨f,fun _ => ‖f‖,integrable_const _,fun z => by
    rw [← Real.norm_eq_abs]
    exact f.norm_coe_le_norm z⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A finite upper-envelope inequality. The starting tests need
only cover a continuous minorant, while the arrival bound may be
merely integrable. -/
structure Ordered (R : Relation X Y) (μ : Measure X) (ν : Measure Y) : Prop where
  regular : ∀ f g, (f,g) ∈ R → Continuous f ∧ Integrable g ν
  comparison : ∀ (S : Finset X) (f : X → X → ℝ) (g : X → Y → ℝ),
    (∀ i ∈ S, (f i,g i) ∈ R) → ∀ a b, Continuous a → Integrable b ν →
    (∀ x, ∃ i ∈ S, a x ≤ f i x) → (∀ i ∈ S, ∀ y, g i y ≤ b y) →
      (∫ x, a x ∂μ) ≤ ∫ y, b y ∂ν

end Gross.Transition

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
