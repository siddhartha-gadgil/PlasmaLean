/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingItoMesh

/-! # Energy integrability and tangential decomposition of angular amplitudes -/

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

theorem AngularGradient.rotation_continuous (d : AngularGradient u G) (l : Fin 3) :
    Continuous (fun x => u.2.2 x l) := by
  simp only [d.rotates]
  apply continuous_finsetSum
  intro j _
  exact (d.continuous j).mul ((EuclideanSpace.proj (𝕜:=ℝ) j).continuous.comp
    ((Rel.Mild.Column.Change.axisVelocity_smooth (n:=1) l).continuous.comp continuous_snd.snd))

theorem amplitude_meas (m : Measurable (frequency y i)) (j : u ∈ tests y i) (l : Fin 3) :
    Measurable (amplitude y i u l) := by
  obtain ⟨_,h⟩ := angular_gradient j
  exact ((measurable_const.mul (m.comp measurable_snd)).sqrt).mul
    ((h.rotation_continuous l).measurable.comp measurable_snd)

theorem Ledger.amplitude_two (p : Ledger D y i univ P Q)
    (m : Measurable (frequency y i)) (b : ∀ q : Space, 0 ≤ y.ν i ‖q‖)
    (j : u ∈ tests y i) (l : Fin 3) : MemLp (amplitude y i u l) 2 Q := by
  have a := amplitude_meas m j l
  apply (memLp_two_iff_integrable_sq a.aestronglyMeasurable).mpr
  apply (p.rate_marked j j).mono' (a.pow_const 2).aestronglyMeasurable
  refine Eventually.of_forall fun z => ?_
  rw [← amp_cov b,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq]
  exact Finset.single_le_sum (f:=fun a => amplitude y i u a z * amplitude y i u a z)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ l)

theorem AngularGradient.represents (d : AngularGradient u G) (y : SI.System W)
    (i : Fin 4) (l : Fin 3) (z : Marked) :
    amplitude y i u l z =
      ∑ j, G j z.2 * amplitude y i (momentumJet y i j) l z := by
  simp only [amplitude,d.rotates,momentum_rot,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
