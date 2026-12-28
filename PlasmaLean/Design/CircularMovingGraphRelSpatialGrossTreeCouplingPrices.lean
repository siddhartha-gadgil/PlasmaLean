/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingEnvelope

/-! # Compatible prices of integrable functions on a pair of states -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Interval

namespace Gross.Transition

variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {R : Relation X Y}
variable [CompactSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure μ]

/-- A quote consists of a test field and a real price. At each
initial point x the arrival function is a test plus a single fee.
Only the diagonal of the initial tests has to be continuous. -/
def Quoted (R : Relation X Y) (μ : Measure X) (ν : Measure Y)
    (q : envelope X ν × ℝ) : Prop :=
  ∃ c : X → ℝ, Continuous c ∧ ∃ b : Y → ℝ, Integrable b ν ∧
    q.2 = (∫ x, c x ∂μ) + ∫ y, b y ∂ν ∧
    ∀ x, ∃ f g, (f,g) ∈ R ∧ f x = c x ∧ ∀ y, q.1.val (x,y) = b y + g y

def quotes (R : Relation X Y) (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) :
    Submodule ℝ (envelope X ν × ℝ) where
  carrier := {q | Quoted R μ ν q}
  zero_mem' := by
    refine ⟨0,continuous_const,0,integrable_zero _ _ _,by simp,?_⟩
    exact fun _ => ⟨0,0,R.zero_mem,rfl,fun _ => (zero_add _).symm⟩
  add_mem' := by
    rintro q r ⟨c,m,b,l,e,p⟩ ⟨d,n,a,k,j,h⟩
    refine ⟨c+d,m.add n,b+a,l.add k,?_,?_⟩
    · have u : Integrable c μ := m.integrable_of_hasCompactSupport (.of_compactSpace _)
      have v : Integrable d μ := n.integrable_of_hasCompactSupport (.of_compactSpace _)
      simp only [Prod.snd_add,Pi.add_apply,integral_add u v,integral_add l k,e,j]
      ring
    intro x
    obtain ⟨f,g,z,y,w⟩ := p x
    obtain ⟨f',g',z',y',w'⟩ := h x
    refine ⟨f+f',g+g',R.add_mem z z',by simp [y,y'],?_⟩
    intro t
    change q.1.val (x,t) + r.1.val (x,t) = _
    rw [w,w',Pi.add_apply,Pi.add_apply]
    ring
  smul_mem' := by
    rintro r q ⟨c,m,b,l,e,p⟩
    refine ⟨fun x => r*c x,continuous_const.mul m,fun y => r*b y,l.const_mul r,?_,?_⟩
    · change r * q.2 = _
      rw [e,integral_const_mul,integral_const_mul,mul_add]
    intro x
    obtain ⟨f,g,z,y,w⟩ := p x
    refine ⟨r • f,r • g,R.smul_mem r z,by simp [y],?_⟩
    intro t
    change r * q.1.val (x,t) = r * b t + r * g t
    rw [w,mul_add]

def fieldMap (R : Relation X Y) (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) :
    quotes R μ ν →ₗ[ℝ] envelope X ν where
  toFun q := q.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def priceMap (R : Relation X Y) (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) :
    quotes R μ ν →ₗ[ℝ] ℝ where
  toFun q := q.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Gross.Transition

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
