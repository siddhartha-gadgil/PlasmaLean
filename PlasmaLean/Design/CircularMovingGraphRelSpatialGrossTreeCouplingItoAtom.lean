/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingItoWeight

/-! # Weighted martingale increments and angular amplitudes -/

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
variable {f h X Y : Book → ℝ} {A B : Fin 3 → Marked → ℝ}
    {G : Fin 3 → State → ℝ} {a' : I}

def increment (u : Transition.Jet State) (v w : I) := realCorrected u w - realCorrected u v

def amplitude (y : SI.System W) (i : Fin 4) (u : Transition.Jet State)
    (l : Fin 3) (z : Marked) := Real.sqrt (2 * frequency y i z.2) * u.2.2 z.2 l

def weightedAmp (y : SI.System W) (i : Fin 4) (u : Transition.Jet State)
    (f : Book → ℝ) (l : Fin 3) (z : Marked) := f z.1 * amplitude y i u l z

def pairAmp (A B : Fin 3 → Marked → ℝ) (z : Marked) := ∑ l, A l z * B l z

theorem amp_cov (b : ∀ q : Space, 0 ≤ y.ν i ‖q‖)
    (u u' : Transition.Jet State) (z : Marked) :
    pairAmp (amplitude y i u) (amplitude y i u') z = rateCov y i u u' z.2 := by
  have a : 0 ≤ frequency y i z.2 := b z.2.2.2
  simp only [pairAmp,amplitude,rateCov,Transition.Jet.bracket,← mul_assoc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_right_comm _ (u.2.2 z.2 l),Real.mul_self_sqrt (mul_nonneg (by norm_num) a)]

theorem weighted_cov (b : ∀ q : Space, 0 ≤ y.ν i ‖q‖)
    (u u' : Transition.Jet State) (f h : Book → ℝ) :
    pairAmp (weightedAmp y i u f) (weightedAmp y i u' h) =
      fun z : Marked => (f*h) z.1 * rateCov y i u u' z.2 := by
  ext z
  rw [← amp_cov b,pairAmp,pairAmp,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

theorem increment_two (j : u ∈ tests y i) (v w : I) : MemLp (increment u v w) 2 P :=
  (p.real_two j w).sub (p.real_two j v)

theorem increment_centered (j : u ∈ tests y i) (q : v ≤ w) :
    P[increment u v w|available v] =ᵐ[P] 0 := by
  have := p.finite
  have a := p.real_martingale j
  apply (condExp_sub (a.integrable w) (a.integrable v) (available v)).trans
  rw [condExp_of_stronglyMeasurable (available.le v) (a.stronglyAdapted v) (a.integrable v)]
  exact ((a.condExp_ae_eq q).sub EventuallyEq.rfl).trans (by rw [sub_self])

theorem weighted_int (j : u ∈ tests y i) (k : u' ∈ tests y i) (d : PastWeight P v f) :
    Integrable (fun z : Marked => f z.1 * rateCov y i u u' z.2) Q := by
  obtain ⟨_,b⟩ := d.bound
  exact (p.rate_marked j k).bdd_mul (d.meas.comp measurable_fst).aestronglyMeasurable (p.lift b)

theorem weighted_moment (j : u ∈ tests y i) (k : u' ∈ tests y i)
    (q : v ≤ w) (d : PastWeight P v f) :
    (∫ z, f z * (increment u v w * increment u' v w) z ∂P) =
      ∫ z in during v.val w.val, f z.1 * rateCov y i u u' z.2 ∂Q := by
  have := p.finite
  have e := p.rate_regular j k
  rw [d.transport ((p.increment_two j v w).integrable_mul (p.increment_two k v w))
    (p.along_int e.1 e.2 v.val w.val) (fun _ m => p.covariance_exact j k q m)]
  simpa using (p.event_weight e.1 (p.weighted_int j k d) MeasurableSet.univ v.val w.val).symm

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
