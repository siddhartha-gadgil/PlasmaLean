/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingSdeColumns

/-! # The compensated covariance product for centered momentum noise -/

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


theorem martingale_initial {M : I → Book → ℝ} (h : Martingale M available P)
    (d : ∀ w, MemLp (M w) 2 P) {f : Book → ℝ}
    (m : StronglyMeasurable[available clockZero] f) (k : MemLp f 2 P) :
    Martingale (fun w => f * M w) available P := by
  have a (v : I) := m.mono (available.mono (show clockZero ≤ v from v.property.1))
  refine ⟨fun v => (a v).mul (h.stronglyAdapted v),?_⟩
  intro v w o
  apply (condExp_mul_of_stronglyMeasurable_left (a v)
    (k.integrable_mul (d w)) (h.integrable w)).trans
  exact EventuallyEq.rfl.mul (h.condExp_ae_eq o)

def noiseProduct (y : SI.System W) (i : Fin 4) (j k : Fin 3) :=
  continuousCov y i (momentumJet y i j) (momentumJet y i k) -
    (fun v => realCorrected (momentumJet y i j) clockZero * realCorrected (momentumJet y i k) v) -
    (fun v => realCorrected (momentumJet y i k) clockZero * noise y i j v)

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

theorem noise_product (j k : Fin 3) : Martingale (noiseProduct y i j k) available P := by
  have a := momentum_test y i j
  have b := momentum_test y i k
  exact ((p.covariance_martingale a b).sub (martingale_initial (p.real_martingale b)
    (p.real_two b) ((p.real_martingale a).stronglyAdapted clockZero) (p.real_two a clockZero))).sub
    (martingale_initial (p.noise_martingale j) (p.noise_square j)
      ((p.real_martingale b).stronglyAdapted clockZero) (p.real_two b clockZero))

theorem noise_value (b : ∀ q : Space, 0 ≤ y.ν i ‖q‖) (j k : Fin 3) :
    ∀ᵐ z ∂P, (∀ v : I, noiseProduct y i j k v z =
      noise y i j v z * noise y i k v z - along (diffusion y i j k) 0 v.val z) ∧
      Continuous (fun v => noiseProduct y i j k v z) := by
  filter_upwards [p.covariance_value (momentum_test y i j) (momentum_test y i k),
    p.real_value (momentum_test y i k),p.noise_continuous j] with z h d a
  constructor
  · intro v
    simp only [noiseProduct,Pi.sub_apply,Pi.mul_apply,noise,h.1,diffusion_eq b]
    ring
  exact (h.2.sub (continuous_const.mul d.2)).sub (continuous_const.mul a)

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
