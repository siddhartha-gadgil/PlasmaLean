/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerCrossings

/-! # Two finite linear readings of marked encounters -/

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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {k : Preparation} {P : Measure Kinetic.Book} {g u₀ : Kinetic.State → ℝ}
  {j : Chart A X} {ξ : Zone k c 1}

def price (j : Chart A X) (ξ : Zone k c 1) (i : Fin 4) (σ : ℝ) (z : Incident) :=
  faceWeight ξ X i z * max (j.speed i σ z) 0

def base (ξ : Zone k c 1) (i : Fin 4) : Measure Incident :=
  volume.restrict (block ξ i ×ˢ Gross.angles)

def weighted (j : Chart A X) (ξ : Zone k c 1) (i : Fin 4) (σ : ℝ)
    (g : Kinetic.State → ℝ) (z : Incident) :=
  price j ξ i σ z * g (Chart.mark X z)

theorem price_cont (j : Chart A X) (ξ : Zone k c 1) (i : Fin 4) (σ : ℝ) :
    Continuous (price j ξ i σ) :=
  (faceWeight_cont ξ i j.smooth).mul (j.speed_cont.max continuous_const)

theorem price_int (j : Chart A X) (ξ : Zone k c 1) (i : Fin 4) (σ : ℝ) :
    Integrable (price j ξ i σ) (base ξ i) :=
  incident_int (block_compact ξ i) (price_cont j ξ i σ)

theorem price_nonneg (j : Chart A X) (ξ : Zone k c 1) (i : Fin 4) (σ : ℝ) :
    ∀ᵐ z ∂base ξ i, 0 ≤ price j ξ i σ z := by
  filter_upwards [ae_restrict_mem ((block_compact ξ i).measurableSet.prod
    (measurableSet_Ioc.prod measurableSet_Ioc))] with z m
  exact mul_nonneg (mul_nonneg (Gross.density_nonneg ξ i m.1.2.1 _) (norm_nonneg _))
    (le_max_right _ _)

structure Reads (j : Chart A X) (ξ : Zone k c 1) (i : Fin 4) (σ : ℝ)
    (P : Measure Kinetic.Book) (g : Kinetic.State → ℝ) : Prop where
  left : Integrable (sum A σ g) P
  right : Integrable (weighted j ξ i σ g) (base ξ i)
  eq : (∫ z, sum A σ g z ∂P) = ∫ z, weighted j ξ i σ g z ∂base ξ i

theorem Reads.of_flux (c : Continuous g)
    (a : Integrable (sum A σ g) P ∧ (∫ z, sum A σ g z ∂P) = Tally.flux j ξ i σ g) :
    Reads j ξ i σ P g := by
  refine ⟨a.1,incident_int (block_compact ξ i)
    ((price_cont j ξ i σ).mul (c.comp j.mark_cont)),?_⟩
  rw [a.2]
  simp only [weighted,price,base,Tally.flux,mul_assoc]

theorem Reads.add (a : Reads j ξ i σ P g) (b : Reads j ξ i σ P u₀) :
    Reads j ξ i σ P (g+u₀) := by
  have l : sum A σ (g+u₀) = fun z => sum A σ g z + sum A σ u₀ z := by
    ext z; simp [sum,Finset.sum_add_distrib]
  have r : weighted j ξ i σ (g+u₀) =
      fun z => weighted j ξ i σ g z + weighted j ξ i σ u₀ z := by
    ext z; simp [weighted,mul_add]
  refine ⟨by rw [l]; exact a.left.add b.left,by rw [r]; exact a.right.add b.right,?_⟩
  rw [l,r,integral_add a.left b.left,integral_add a.right b.right,a.eq,b.eq]

theorem Reads.sub (a : Reads j ξ i σ P g) (b : Reads j ξ i σ P u₀) :
    Reads j ξ i σ P (g-u₀) := by
  have l : sum A σ (g-u₀) = fun z => sum A σ g z - sum A σ u₀ z := by
    ext z; simp [sum,Finset.sum_sub_distrib]
  have r : weighted j ξ i σ (g-u₀) =
      fun z => weighted j ξ i σ g z - weighted j ξ i σ u₀ z := by
    ext z; simp [weighted,mul_sub]
  refine ⟨by rw [l]; exact a.left.sub b.left,by rw [r]; exact a.right.sub b.right,?_⟩
  rw [l,r,integral_sub a.left b.left,integral_sub a.right b.right,a.eq,b.eq]

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
