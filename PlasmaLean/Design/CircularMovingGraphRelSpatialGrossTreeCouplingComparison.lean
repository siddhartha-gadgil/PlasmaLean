/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingMultipliers

/-! # An exponential test imposes a support inequality on both couplings -/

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

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {P Q : Measure (State × State)}

variable {u : Transition.Jet State} {w : State → ℝ}
variable (p : Transition.Slab (tests y i) (incoming D y i r s) (outgoing D y i r s)
  (occupied D y i r s) P Q)
include p

/-- If the negative generator dominates the observable, both the end and
occupation integrals can be charged to the initial observation. -/
theorem comparison (d : Regular D) (l : r ≤ s) (h : u ∈ tests y i) (f : Continuous u.1)
    (g : Integrable u.2.1 (occupied D y i r s)) (b : ∀ z, u.2.1 z ≤ -u.1 z)
    (a : Continuous w) (n : ∀ z, 0 ≤ w z) :
    (∫ z, w z.1 * u.1 z.2 ∂(P+Q)) ≤ ∫ z, w z * u.1 z ∂incoming D y i r s := by
  have := p.finite
  have := p.finite_occ
  have c := compact d y i r s
  have k : Continuous (fun z : State × State => w z.1 * u.1 z.2) :=
    (a.comp continuous_fst).mul (f.comp continuous_snd)
  have j : Integrable (fun z => w z.1 * u.1 z.2) P := by
    rw [← Measure.restrict_eq_self_of_ae_mem
      (show ∀ᵐ z ∂P, z ∈ chamber D y i r s ×ˢ chamber D y i r s from endpoints p d l)]
    exact k.continuousOn.integrableOn_compact (c.prod c)
  have m : Integrable (fun z => w z.1 * u.1 z.2) Q := by
    rw [← Measure.restrict_eq_self_of_ae_mem
      (show ∀ᵐ z ∂Q, z ∈ chamber D y i r s ×ˢ chamber D y i r s from visits p d l)]
    exact k.continuousOn.integrableOn_compact (c.prod c)
  have e : (∫ z, w z.1 * u.2.1 z.2 ∂Q) ≤ ∫ z, -(w z.1 * u.1 z.2) ∂Q := by
    apply integral_mono (visit_int p d l (u:=u) g a) m.neg
    intro z
    change w z.1 * u.2.1 z.2 ≤ -(w z.1 * u.1 z.2)
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (b _) (n _)
  rw [integral_neg] at e
  rw [integral_add_measure j m]
  linarith only [e,continuous_test p d l h a]

/-- An exponentially amplified test detects any violation of one of
the affine light-speed inequalities. -/
theorem score_bound (d : Regular D) (l : r ≤ s) {F : State → ℝ} (c : Continuous F)
    {ρ : ℝ} (h : u ∈ tests y i) (v : ∀ z, u.1 z = Real.exp (ρ * F z))
    (g : Integrable u.2.1 (occupied D y i r s)) (b : ∀ z, u.2.1 z ≤ -u.1 z) :
    (∫ z, Real.exp (ρ * (F z.2 - F z.1)) ∂(P+Q)) ≤ (incoming D y i r s).real univ := by
  have f : Continuous u.1 := by rw [funext v]; fun_prop
  let w (x : State) := Real.exp (-(ρ*F x))
  have k : Continuous w := by unfold w; fun_prop
  have m := comparison p d l h f g b k (fun _ => (Real.exp_pos _).le)
  have e (x y : State) : w x * u.1 y = Real.exp (ρ * (F y - F x)) := by
    unfold w
    rw [v,← Real.exp_add]
    congr 1
    ring
  have a (x : State) : w x * u.1 x = 1 := by rw [e,sub_self,mul_zero,Real.exp_zero]
  simp only [a,e,integral_const,smul_eq_mul,mul_one] at m
  exact m

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
