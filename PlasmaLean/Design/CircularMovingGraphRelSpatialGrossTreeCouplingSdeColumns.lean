/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingSdeDrift

/-! # Square integrability of the rotating noise coefficients -/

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


theorem sigma_regular (m : Measurable (frequency y i)) (j l : Fin 3) :
    Measurable (sigma y i j l) := by
  have a : Measurable (fun x : State => axisVelocity l x.2.2 j) := by
    exact (EuclideanSpace.proj (𝕜:=ℝ) j).continuous.measurable.comp
      ((Rel.Mild.Column.Change.axisVelocity_smooth (n:=1) l).continuous.measurable.comp
        (measurable_snd.comp measurable_snd))
  exact ((measurable_const.mul m).sqrt).mul a

theorem sigma_control (y : SI.System W) (i : Fin 4) (j l : Fin 3) (x : State) :
    ‖sigma y i j l x ^ 2‖ ≤ diffusion y i j j x := by
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq]
  exact Finset.single_le_sum (f:=fun a => sigma y i j a x * sigma y i j a x)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ l)

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

theorem diffusion_regular (b : ∀ q : Space, 0 ≤ y.ν i ‖q‖) (j k : Fin 3) :
    Measurable (diffusion y i j k) ∧ Integrable (diffusion y i j k) (occupied D y i 0 10) := by
  rw [diffusion_eq b]
  exact p.rate_regular (momentum_test y i j) (momentum_test y i k)

theorem sigma_two (m : Measurable (frequency y i)) (b : ∀ q : Space, 0 ≤ y.ν i ‖q‖)
    (j l : Fin 3) : MemLp (sigma y i j l) 2 (occupied D y i 0 10) := by
  have a := sigma_regular m j l
  apply (memLp_two_iff_integrable_sq a.aestronglyMeasurable).mpr
  exact (p.diffusion_regular b j j).2.mono' (a.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall (sigma_control y i j l))

theorem sigma_lived (m : Measurable (frequency y i)) (b : ∀ q : Space, 0 ≤ y.ν i ‖q‖)
    (j l : Fin 3) :
    (∀ᵐ z ∂P, MemLp (fun t => sigma y i j l (travel z t)) 2 (volume.restrict (lived z))) ∧
      Integrable (fun z => ∫ t in lived z, sigma y i j l (travel z t)^2) P := by
  have a := sigma_regular m j l
  have d := p.path_int (a.pow_const 2) (p.sigma_two m b j l).integrable_sq
  constructor
  · filter_upwards [d.1] with z h
    exact (memLp_two_iff_integrable_sq (a.comp (travel_meas z)).aestronglyMeasurable).mpr h
  simpa [Real.norm_eq_abs,sq_abs] using d.2

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
