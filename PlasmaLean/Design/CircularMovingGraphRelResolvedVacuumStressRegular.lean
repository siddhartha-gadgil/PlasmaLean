/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVacuumStressRow

/-! # Continuous differentiability of the initial velocity tensor by compact integration -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Resolved.Onset
open Flight.Species Kernel Angular
open Velocity

namespace Velocity
open RelBackground

variable {F : Flight.Species.Phase → ℝ} {G : Flight.Species.Momentum → Space}

theorem moment_smooth (a : TestProfile F) (g : Continuous G) :
    ContDiff ℝ 1 (moment F G) := by
  refine contDiff_one_iff_fderiv.mpr ⟨fun z => (moment_diff a g z).2.differentiableAt,?_⟩
  let D := derivativeRow F G
  have c := derivativeRow_cont a g
  have k : HasCompactSupport (Function.uncurry D) := by
    apply HasCompactSupport.intro a.derivative_compact.isCompact
    intro z h
    have w := image_eq_zero_of_notMem_tsupport h
    simp [Function.uncurry,D,derivativeRow,w]
  let K := Prod.snd '' tsupport (Function.uncurry D)
  have b : IsCompact K := k.isCompact.image continuous_snd
  have h : fderiv ℝ (moment F G) = fun x => ∫ p in K, D x p ∂Flight.Species.μ := by
    funext x
    rw [(moment_diff a g x).2.fderiv]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p j
    exact image_eq_zero_of_notMem_tsupport (f:=Function.uncurry D) (x:=(x,p)) (fun m => j ⟨_,m,rfl⟩)
  rw [h]
  exact continuous_parametric_integral_of_continuous c b

theorem moment_compact (a : TestProfile F) (G : Flight.Species.Momentum → Space) :
    HasCompactSupport (moment F G) := by
  apply HasCompactSupport.intro (a.compact.isCompact.image continuous_fst)
  intro x h
  have r (p : Flight.Species.Momentum) : F (x,p) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun m => h ⟨_,m,rfl⟩)
  simp only [moment,r,zero_smul,integral_zero]

end Velocity

end Resolved.Onset
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
