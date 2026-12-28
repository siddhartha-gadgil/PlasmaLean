/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingConnect
public import TauCeti.Probability.Kernel.IonescuTulcea.Traj

/-! # A common history for arbitrary increasing sequences of observation times -/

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

/-- Ordered phase observations up to and including index n. -/
abbrev Past (n : ℕ) := Finset.Iic n → State

/-- Restriction to the available history. -/
def past (n : ℕ) : (ℕ → State) → Past n := Preorder.frestrictLe (π:=fun _ => State) n

/-- The endpoint of a finite history. -/
def now (n : ℕ) (w : Past n) : State := w ⟨n,Finset.mem_Iic.mpr le_rfl⟩

/-- Past coordinates are Borel observables. -/
theorem past_meas (n : ℕ) : Measurable (past n) :=
  Preorder.measurable_frestrictLe (X:=fun _ => State) _

/-- Reading the last available state is measurable. -/
theorem now_meas (n : ℕ) : Measurable (now n) := measurable_pi_apply _

/-- Read the conditional kernel at the current state of a prefix. -/
def nextLaw (K : ℕ → Kernel State State) (n : ℕ) : Kernel (Past n) State :=
  (K n).comap (now n) (now_meas n)

/-- A Markov endpoint kernel remains normalized on histories. -/
instance nextLaw_markov (K : ℕ → Kernel State State) (n : ℕ)
    [IsMarkovKernel (K n)] : IsMarkovKernel (nextLaw K n) := by
  unfold nextLaw
  infer_instance

/-- A finite occupation kernel remains finite on histories. -/
instance nextLaw_finite (K : ℕ → Kernel State State) (n : ℕ)
    [IsFiniteKernel (K n)] : IsFiniteKernel (nextLaw K n) := by
  unfold nextLaw
  infer_instance

/-- Joint history and next endpoint, or history and next occupation. -/
def joined (H : Measure (ℕ → State)) (J : ℕ → Kernel State State) (n : ℕ) :=
  H.map (past n) ⊗ₘ nextLaw J n

/-- A single finite law on complete sequences, together with the transition
and conditional occupation kernels used to build it. -/
structure Grid (D : Set Space) (y : SI.System W) (i : Fin 4) (τ : ℕ → ℝ)
    (H : Measure (ℕ → State)) (K L : ℕ → Kernel State State) : Prop where
  step : ∀ n, Bridge D y i (τ n) (τ (n+1)) (K n) (L n)
  finite : IsFiniteMeasure H
  initial : H.map (fun w => w 0) = snapshot D y i (τ 0)
  joint : ∀ n, joined H K n = H.map (fun w => (past n w,w (n+1)))

/-- The Ionescu–Tulcea construction, including its finite-measure version
in Tau Ceti, yields a full sequence without any normalization by total
particle mass. Equal times are permitted. -/
theorem grid (d : Regular D) (p : KineticBalance D y i R)
    (b : ∀ v : Space, 0 ≤ y.ν i ‖v‖) (m : Monotone τ) (c : ∀ n, τ n ∈ I) :
    ∃ H K L, Grid D y i τ H K L := by
  have step (n : ℕ) : ∃ K L, Bridge D y i (τ n) (τ (n+1)) K L := by
    obtain ⟨K,L,h⟩ := conditional d p b (c n) (c (n+1)) (m (Nat.le_succ n))
    exact ⟨_,_,h.bridge (c n) (c (n+1))⟩
  choose K L h using step
  have : ∀ n, IsMarkovKernel (K n) := fun n => (h n).endpoint
  have := snapshot_finite d y i (τ 0)
  let H := Kernel.trajMeasure (X:=fun _ => State) (snapshot D y i (τ 0)) (nextLaw K)
  exact ⟨H,K,L,h,inferInstance,Kernel.trajMeasure_map_eval_zero (X:=fun _ => State),
    fun n => Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite
      (X:=fun _ => State) n⟩

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
