/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitExposureFinite

/-! # Position tests and momentum-linear moments in the magnetic layer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Classical Interval
namespace Orbit
open Gross.Tree.Kinetic
open Bath.Burn.Retain


open Gross Gross.Tree Transition
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
namespace Magnetic

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B} {ℓ : ℝ} {F : Space → Space}
    {h : Space → ℝ} {s : Gross.Tree.Kinetic.State}

abbrev Phase := Gross.Tree.Kinetic.State

def scalar (i : Fin 4) (h : Space → ℝ) : Jet Phase :=
  (fun z => h z.2.1,fun z => fderiv ℝ h z.2.1 (SI.speed i z.2.2),0)

theorem scalar_mem (y : SI.System W) (i : Fin 4) (a : ContDiff ℝ ∞ h) :
    scalar i h ∈ tests y i := by
  have e : Kinetic.tensor y i 1 h 1 = scalar i h := by
    ext z j
    · simp [Kinetic.tensor,pairRead,scalar]
    · obtain ⟨t,x,p⟩ := z
      have l : Bath.AngleTest.lap (1 : Space → ℝ) p = 0 := SI.lap_zero (fun _ _ _ => rfl) p
      simp [Kinetic.tensor,generator_si,l,scalar]
    simp [Kinetic.tensor,Kinetic.rotation,Bath.AngleTest.curve,Function.comp_def,scalar]
  rw [← e]
  exact tensor_mem y i contDiff_const a contDiff_const

def moment (y : SI.System W) (i : Fin 4) (F : Space → Space) : Jet Phase :=
  (fun z => ⟪z.2.2,F z.2.1⟫,
   fun z => ⟪angularDrift y i z,F z.2.1⟫ +
     ⟪z.2.2,fderiv ℝ F z.2.1 (SI.speed i z.2.2)⟫,
   fun z j => ⟪axisVelocity j z.2.2,F z.2.1⟫)

theorem inner_sum (x y : Space) : ⟪x,y⟫ = ∑ j, y j * x j := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]

theorem moment_mem (y : SI.System W) (i : Fin 4) (a : ContDiff ℝ ∞ F) :
    moment y i F ∈ tests y i := by
  let pr := fun j => EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) j
  let c := fun j => pr j ∘ F
  have d (j : Fin 3) (x : Space) (v : Space) :
      fderiv ℝ (c j) x v = fderiv ℝ F x v j := by
    rw [show c j = pr j ∘ F from rfl,fderiv_comp _ (pr j).differentiableAt
      (a.differentiable (by simp) x),ContinuousLinearMap.fderiv]
    rfl
  have e : moment y i F = ∑ j, Jet.product (frequency y i)
      (scalar i (c j)) (momentumJet y i j) := by
    ext z j
    · simp [Fin.sum_univ_three,Jet.product,moment,scalar,momentum_first,inner_sum,c,pr]
    · simp only [moment,inner_sum,Fin.sum_univ_three,Prod.snd_add,Prod.fst_add,Pi.add_apply,
        Jet.product,Jet.bracket,scalar,momentum_first,momentum_ito,d]
      simp [c,pr]
      ring
    simp [moment,inner_sum,Fin.sum_univ_three,Jet.product,scalar,momentum_rot,c,pr]
  rw [e]
  exact Submodule.sum_mem _ fun j _ =>
    (Kinetic.closed y i).mul _ (scalar_mem y i ((pr j).contDiff.comp a)) _ (momentum_test y i j)

end Magnetic

end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
