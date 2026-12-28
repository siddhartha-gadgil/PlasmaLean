/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingTensor

/-! # A closed diffusion test algebra for the measured kinetic equation -/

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

theorem tensor_time (y : SI.System W) (i : Fin 4) (α : ℝ → ℝ) :
    tensor y i α 1 1 =
      (fun z => α z.1,fun z => deriv α z.1,0) := by
  ext z j
  · simp [tensor,pairRead]
  · have k (p : Space) : Bath.AngleTest.lap (1 : Space → ℝ) p = 0 := by
      simp [Bath.AngleTest.lap,Bath.AngleTest.curve,Function.comp_def]
    simp [tensor,pairRead,generator,y.scattering,k]
  simp [tensor,rotation,Bath.AngleTest.curve,Function.comp_def]

theorem closed (y : SI.System W) (i : Fin 4) :
    Transition.Closed (tests y i) (frequency y i) := by
  apply Transition.closed_span
  · refine ⟨1,1,1,contDiff_const,contDiff_const,contDiff_const,?_⟩
    rw [tensor_time]
    ext z j <;> simp [Transition.Jet.constant]
  rintro _ ⟨α,φ,ψ,a,f,g,rfl⟩ _ ⟨β,θ,ξ,b,h,k,rfl⟩
  exact ⟨_,_,_,a.mul b,f.mul h,g.mul k,tensor_product y i a f g b h k⟩

theorem tensor_cont (y : SI.System W) (i : Fin 4)
    (a : ContDiff ℝ ∞ α) (f : ContDiff ℝ ∞ φ) (g : ContDiff ℝ ∞ ψ) :
    Continuous (tensor y i α φ ψ).1 := by
  have := a.continuous
  have := f.continuous
  have := g.continuous
  simp only [tensor,pairRead]
  fun_prop

theorem tensor_meas (y : SI.System W) (i : Fin 4)
    (a : ContDiff ℝ ∞ α) (f : ContDiff ℝ ∞ φ) (g : ContDiff ℝ ∞ ψ) :
    Measurable (tensor y i α φ ψ).2.1 := by
  have := a.continuous
  have := f.continuous
  have := g.continuous
  have := a.continuous_deriv (by simp)
  have := f.continuous_fderiv (by simp)
  have := g.continuous_fderiv (by simp)
  have := (y.u i).velocity.continuous
  have m : Measurable (fun z : State => (y.u i).A z.1 z.2.1 z.2.2) :=
    (y.u i).acceleration.comp
      ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
  have := ((y.u i).angular ψ g).1
  simp only [tensor,pairRead,generator]
  fun_prop

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
