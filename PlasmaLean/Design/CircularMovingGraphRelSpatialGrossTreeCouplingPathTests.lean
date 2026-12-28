/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingPathDrift

/-! # Spatial displacement and signed electric power as null angular tests -/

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

/-- Spatial coordinate tests carry the true relativistic velocity
in metres per second and zero angular derivative. -/
theorem position_test (y : SI.System W) (i : Fin 4) (j : Fin 3) :
    ((fun z : State => z.2.1 j), (fun z => SI.speed i z.2.2 j), 0) ∈ tests y i := by
  let f : Space →L[ℝ] ℝ := EuclideanSpace.proj j
  have e : tensor y i 1 f 1 =
      ((fun z : State => z.2.1 j), (fun z => SI.speed i z.2.2 j), 0) := by
    ext z k
    · simp [tensor,pairRead,f]
    · obtain ⟨t,x,p⟩ := z
      have h : Bath.AngleTest.lap (1 : Space → ℝ) p = 0 := SI.lap_zero (fun _ _ _ => rfl) p
      simp [tensor,generator_si,h,f.fderiv]
      rfl
    simp [tensor,rotation,Bath.AngleTest.curve,Function.comp_def]
  rw [← e]
  exact tensor_mem y i contDiff_const f.contDiff contDiff_const

/-- Magnetic force and angular scattering both vanish in the
relativistic energy test, including at zero momentum. -/
theorem energy_test (y : SI.System W) (i : Fin 4) :
    ((fun z : State => SI.kinetic i z.2.2),
     (fun z => SI.charge i * ⟪y.E z.1 z.2.1,SI.speed i z.2.2⟫), 0) ∈ tests y i := by
  have e : tensor y i 1 1 (SI.kinetic i) =
      ((fun z : State => SI.kinetic i z.2.2),
       (fun z => SI.charge i * ⟪y.E z.1 z.2.1,SI.speed i z.2.2⟫), 0) := by
    ext z k
    · simp [tensor,pairRead]
    · obtain ⟨t,x,p⟩ := z
      simp [tensor,generator_si,SI.lap_kinetic,SI.electric]
    have h : Bath.AngleTest.curve (SI.kinetic i) k z.2.2 = fun _ => SI.kinetic i z.2.2 := by
      funext t
      change SI.kinetic i (Bath.turn t (k,true) z.2.2) = _
      rw [SI.kinetic,SI.kinetic,Capped.labWeight,Capped.labWeight,Capped.shellEnergy,
        Capped.shellEnergy,Bath.turn_norm_sq]
    simp [tensor,rotation,h]
  rw [← e]
  exact tensor_mem y i contDiff_const contDiff_const (SI.smooth i)

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
