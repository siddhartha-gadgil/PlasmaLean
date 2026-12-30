/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Analysis.SumIntegralComparisons
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlankLaw

/-! # A monotone layer integral by equal subdivisions -/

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
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t Δ : ℝ}


variable {B C H δ₀ δ a Z₀ : ℝ} {U : Set Space} {p r h : ℝ}

namespace Moment

def mesh (f : ℝ → ℝ) (d : ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range n, f (j * (d/n)) * (d/n)

variable {f : ℝ → ℝ} {d : ℝ}

theorem sandwich (pd : 0 < d) (b : AntitoneOn f (Icc 0 d)) {n : ℕ} (p : 0 < n) :
    let I := ∫ x in (0:ℝ)..d, f x
    I ≤ mesh f d n ∧ mesh f d n ≤ I + (f 0 - f d) * (d/n) := by
  let u := d/n
  have v : 0 < u := by unfold u; positivity
  have w : (n:ℝ)*u=d := by unfold u; field_simp
  let g := fun x : ℝ => f (x*u)
  have anti : AntitoneOn g (Icc 0 (0+(n:ℝ))) := by
    intro x i y j l
    simp only [zero_add,mem_Icc] at i j
    exact b ⟨mul_nonneg i.1 v.le,(mul_le_mul_of_nonneg_right i.2 v.le).trans_eq w⟩
      ⟨mul_nonneg j.1 v.le,(mul_le_mul_of_nonneg_right j.2 v.le).trans_eq w⟩
      (mul_le_mul_of_nonneg_right l v.le)
  have lo := mul_le_mul_of_nonneg_left anti.integral_le_sum v.le
  have hi := mul_le_mul_of_nonneg_left anti.sum_le_integral v.le
  unfold g at lo hi
  rw [intervalIntegral.mul_integral_comp_mul_right] at lo hi
  simp only [zero_add,zero_mul,w] at lo hi
  have eq := Finset.sum_range_sub (fun n : ℕ => f (n*u)) n
  rw [Finset.sum_sub_distrib,Nat.cast_zero,zero_mul,w] at eq
  dsimp only
  rw [mesh,← Finset.sum_mul]
  refine ⟨by rwa [mul_comm] at lo,?_⟩
  have e := congrArg (fun z : ℝ => z*u) eq
  change (∑ j ∈ Finset.range n, f (j*u)) * u ≤ _ + (f 0 - f d)*u
  linarith only [hi,e]

theorem mesh_limit (pd : 0 < d) (b : AntitoneOn f (Icc 0 d)) :
    Tendsto (mesh f d) atTop (𝓝 (∫ x in (0:ℝ)..d, f x)) := by
  have l : Tendsto (fun n : ℕ => d/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have g := (l.const_mul (f 0 - f d)).const_add (∫ x in (0:ℝ)..d, f x)
  rw [mul_zero,add_zero] at g
  refine tendsto_const_nhds.squeeze' g ?_ ?_
  · exact (eventually_gt_atTop (0:ℕ)).mono fun _ j => (sandwich pd b j).1
  exact (eventually_gt_atTop (0:ℕ)).mono fun _ j => (sandwich pd b j).2

end Moment

end Encounter
end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
