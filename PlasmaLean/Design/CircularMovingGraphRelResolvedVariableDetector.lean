/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableLocalized

/-! # The actual interface detector belongs to the position-weighted algebra -/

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

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure
open Gross Gross.Tree Gross.Transition
namespace Maximal.Spatial
open Orbit Orbit.Magnetic
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t ε : ℝ}
variable {u v : Gross.Transition.Jet Gross.Tree.Kinetic.State} {r c : ℝ}
variable {g : Gross.Tree.Kinetic.State → ℝ} {φ ψ : Space → ℝ}

variable {B : Space → Space} {k : Collar B} {ℓ : ℝ} {F : Space → Space}
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic

theorem moment_mem (y : SI.System W) (i : Fin 4) (a : ContDiff ℝ 1 F) :
    Orbit.Magnetic.moment y i F ∈ wide y i := by
  let pr := fun j => EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) j
  let c := fun j => pr j ∘ F
  have d (j : Fin 3) (x : Space) (v : Space) :
      fderiv ℝ (c j) x v = fderiv ℝ F x v j := by
    rw [show c j = pr j ∘ F from rfl,fderiv_comp _ (pr j).differentiableAt
      (a.differentiable (by simp) x),ContinuousLinearMap.fderiv]
    rfl
  have e : Orbit.Magnetic.moment y i F = ∑ j, Jet.product (frequency y i)
      (scalar i (c j)) (momentumJet y i j) := by
    ext z j
    · simp [Fin.sum_univ_three,Jet.product,Orbit.Magnetic.moment,scalar,momentum_first,inner_sum,c,pr]
    · simp only [Orbit.Magnetic.moment,inner_sum,Fin.sum_univ_three,Prod.snd_add,Prod.fst_add,Pi.add_apply,
        Jet.product,Jet.bracket,scalar,momentum_first,momentum_ito,d]
      simp [c,pr]
      ring
    simp [Orbit.Magnetic.moment,inner_sum,Fin.sum_univ_three,Jet.product,scalar,momentum_rot,c,pr]
  rw [e]
  exact Submodule.sum_mem _ fun j _ =>
    (closed y i).mul _ (scalar_mem y i ((pr j).contDiff.comp a)) _ (includes (momentum_test y i j))


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem regular (m : Mask k) {f : Space → E}
    (h : ∀ x ∈ k.Ω, ContDiffAt ℝ 1 f x) :
    ContDiff ℝ 1 (m.localize f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases a : x ∈ k.Ω
  · exact (m.smooth.of_le (by simp)).contDiffAt.smul (h x a)
  refine (contDiffAt_const (c:=(0:E))).congr_of_eventuallyEq ?_
  filter_upwards [m.off x a] with z e
  rw [Mask.localize,e,zero_smul]


variable (m : Mask k) (ℓ : ℝ) (i : Fin 4)

theorem variable_mem (y : SI.System W) (c : Interface.RegularCollar k) :
    variableJet m ℓ i y ∈ wide y i := by
  have d : ContDiff ℝ 1 (fun x : Space => ℓ⁻¹ • x) := contDiff_id.const_smul _
  exact (wide y i).add_mem
    (scalar_mem y i ((regular m c.level).comp d))
    (moment_mem y i (((regular m c.correction).comp d).const_smul _))

theorem detector_mem (y : SI.System W) (c : Interface.RegularCollar k) :
    detector m ℓ i y ∈ wide y i := by
  have a := variable_mem m ℓ i y c
  refine (wide y i).add_mem ((closed y i).mul _ a _ a) (scalar_mem y i ?_)
  have h : ContDiff ℝ 1 m.η := m.smooth.of_le (by simp)
  unfold Orbit.Magnetic.guard
  fun_prop


end Maximal.Spatial

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
