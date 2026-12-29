/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingSdeProduct

/-! # The coordinate stochastic momentum equation in martingale form -/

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


/-- The compensated momentum is a continuous square-integrable
martingale, starting at zero with covariance density σσᵀ during life.
The drift and diffusion columns are explicit. This martingale formulation
does not specify a Brownian driver on the history space. -/
structure AngularSystem (D : Set Space) (y : SI.System W) (i : Fin 4) (P : Measure Book) : Prop
    extends Covariant D y i P where
  nonnegative : ∀ q : Space, 0 ≤ y.ν i ‖q‖
  coefficients : ∀ j l : Fin 3, Measurable (sigma y i j l) ∧
    MemLp (sigma y i j l) 2 (occupied D y i 0 10) ∧
    (∀ᵐ z ∂P, MemLp (fun t => sigma y i j l (travel z t)) 2 (volume.restrict (lived z))) ∧
    Integrable (fun z => ∫ t in lived z, sigma y i j l (travel z t)^2) P
  martingale : ∀ j : Fin 3, Martingale (noise y i j) available P ∧
    (∀ v : I, MemLp (noise y i j v) 2 P) ∧
    ∀ᵐ z ∂P, Continuous (fun v => noise y i j v z)
  compensated : ∀ j k : Fin 3, Martingale (noiseProduct y i j k) available P ∧
    ∀ᵐ z ∂P, (∀ v : I, noiseProduct y i j k v z =
      noise y i j v z * noise y i k v z - along (diffusion y i j k) 0 v.val z) ∧
      Continuous (fun v => noiseProduct y i j k v z)
  increments : ∀ j k : Fin 3, ∀ v w : I, v ≤ w →
    ∀ V : Set Book, MeasurableSet[available v] V →
    (∫ z in V, (noise y i j w z - noise y i j v z) *
      (noise y i k w z - noise y i k v z) ∂P) =
      ∫ z in V, along (diffusion y i j k) v.val w.val z ∂P
  momentum : ∀ᵐ z ∂P, IntegrableOn (pathDrift y i z) (lived z) ∧
    ∀ v w : I, v ≤ w →
      particleMomentum z w.val - particleMomentum z v.val =
        (∫ t in Ioc v.val w.val ∩ lived z, pathDrift y i z t) +
          (pathNoise y i w z - pathNoise y i v z)

theorem Ledger.angular_system (p : Ledger D y i univ P Q) (r : KineticBalance D y i R)
    (m : Measurable (frequency y i)) (b : ∀ q : Space, 0 ≤ y.ν i ‖q‖) :
    AngularSystem D y i P :=
  ⟨p.covariant r,b,fun j l => ⟨sigma_regular m j l,p.sigma_two m b j l,p.sigma_lived m b j l⟩,
    fun j => ⟨p.noise_martingale j,p.noise_square j,p.noise_continuous j⟩,
    fun j k => ⟨p.noise_product j k,p.noise_value b j k⟩,
    fun j k _ _ h _ q => p.noise_covariance b j k h q,p.drift_vector⟩

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
