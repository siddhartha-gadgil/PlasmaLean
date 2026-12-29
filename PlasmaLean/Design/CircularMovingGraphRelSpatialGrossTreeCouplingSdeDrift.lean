/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingSdeNoise

/-! # Pathwise momentum drift and continuous martingale increments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {g : State → ℝ} {z : Book} {v w : I}
variable {u' : Transition.Jet State} {V : Set Book}

variable {j k l : Fin 3}


def pathDrift (y : SI.System W) (i : Fin 4) (z : Book) (t : ℝ) :=
  angularDrift y i (t,(travel z t).2)

def pathNoise (y : SI.System W) (i : Fin 4) (v : I) (z : Book) : Space :=
  WithLp.toLp 2 fun j => noise y i j v z

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

theorem lived_eq : ∀ᵐ z ∂P, ∀ t ∈ lived z, travel z t = (t,(travel z t).2) := by
  filter_upwards [p.real_support,p.inside] with z k v t q
  have a : (z first).1 ∈ I := (v first).1
  have b : (z last).1 ∈ I := (v last).1
  have c := k.2.2 t ⟨a.1.trans q.1.le,q.2.trans b.2⟩
  rw [min_eq_left q.2,max_eq_right q.1.le] at c
  exact Prod.ext c rfl

theorem drift_component (j : Fin 3) :
    ∀ᵐ z ∂P, IntegrableOn (fun t => pathDrift y i z t j) (lived z) ∧
      ∀ v w : I, v ≤ w →
        particleMomentum z w.val j - particleMomentum z v.val j =
          (∫ t in Ioc v.val w.val ∩ lived z, pathDrift y i z t j) +
            (noise y i j w z - noise y i j v z) := by
  have e := (p.regularity (momentum_test y i j)).2
  filter_upwards [p.real_value (momentum_test y i j),(p.path_int e.1 e.2).1,p.lived_eq]
    with z m k a
  have l (t : ℝ) (h : t ∈ lived z) :
      (momentumJet y i j).2.1 (travel z t) = pathDrift y i z t j := by
    rw [momentum_ito]
    exact congrArg (fun x => angularDrift y i x j) (a t h)
  refine ⟨k.congr_fun l measurableSet_Ioc,?_⟩
  intro v w h
  have b : along (momentumJet y i j).2.1 v.val w.val z =
      ∫ t in Ioc v.val w.val ∩ lived z, pathDrift y i z t j :=
    setIntegral_congr_fun (measurableSet_Ioc.inter measurableSet_Ioc) fun _ q => l _ q.2
  rw [noise_sub,m.1,m.1,compensatedAt,compensatedAt,
    along_add k v.property.1 (show v.val ≤ w.val from h),b,momentum_first,momentum_first]
  unfold particleMomentum
  ring

theorem drift_vector :
    ∀ᵐ z ∂P, IntegrableOn (pathDrift y i z) (lived z) ∧
      ∀ v w : I, v ≤ w →
        particleMomentum z w.val - particleMomentum z v.val =
          (∫ t in Ioc v.val w.val ∩ lived z, pathDrift y i z t) +
            (pathNoise y i w z - pathNoise y i v z) := by
  filter_upwards [ae_all_iff.mpr p.drift_component] with z h
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have d : IntegrableOn (pathDrift y i z) (lived z) :=
    L.integrable_comp_iff.mp (MeasureTheory.Integrable.of_eval fun j => (h j).1)
  refine ⟨d,?_⟩
  intro v w e
  have q := d.mono_set (inter_subset_right (s:=Ioc v.val w.val))
  ext j
  let c : Space →L[ℝ] ℝ := EuclideanSpace.proj j
  change c (_ - _) = c (_ + _)
  rw [map_sub,map_add,← c.integral_comp_comm q,map_sub]
  exact (h j).2 v w e

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
