/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedLaunchStressExact

/-! # Pointwise Maxwell current, momentum, and pressure for the same smooth phase density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel Average InnerProductSpace
namespace LaunchStress
variable {a : Preparation} {c N : ℝ} {z : Zone a c N} {q P l Rₘ C : ℝ}
variable {J : Space} {S : Space →ₗ[ℝ] Space} {f : Flight.Species.Seed (charges q)}


def particleCurrent (q : ℝ) (F : PhasePoint → ℝ) :=
  ∫ y, F y • (charges q y.1 • V (masses y.1) y.2) ∂Flight.Species.μ

def particleCharge (q : ℝ) (F : PhasePoint → ℝ) :=
  ∫ y, F y * charges q y.1 ∂Flight.Species.μ

theorem electric_injective : Function.Injective electricMap := by
  intro x y h
  change electric x = electric y at h
  ext i
  fin_cases i
  · simpa [electric] using congrArg (fun X : MaxwellGroup.Fiber => X 0) h
  · simpa [electric] using congrArg (fun X : MaxwellGroup.Fiber => X 1) h
  simpa [electric] using congrArg (fun X : MaxwellGroup.Fiber => X 2) h

theorem current (h : Prepared z q l P Rₘ C J S f) : particleCurrent q f.val = J := by
  have i : Integrable (fun y => f.val y • (charges q y.1 • V (masses y.1) y.2)) Flight.Species.μ :=
    (f.cont.smul (((continuous_of_discreteTopology : Continuous (charges q)).comp
      continuous_fst).smul velocity_continuous)).integrable_of_hasCompactSupport f.compact.smul_right
  apply electric_injective
  rw [particleCurrent,← electricMap.integral_comp_comm i]
  refine Eq.trans (integral_congr_ae ?_) h.current
  filter_upwards with y
  rw [map_smul,map_smul]
  rfl

theorem pointwise {d : Data} {K : ℝ} {Ω : Set Space}
    (a : SpatialLaunch z q Rₘ C K Ω d) (x : Space)
    (s : ∀ e t, ⟪d.stress x e,t⟫ = ⟪e,d.stress x t⟫) :
    let F : PhasePoint → ℝ := fun y => launch z q d (x,y)
    particleCharge q F = 0 ∧ particleMomentum F = 0 ∧ particleCurrent q F = d.current x ∧
      ∀ e, particleRow F e = d.pressure x • e+d.stress x e := by
  have h := a.prepared x
  have j : (fun y => launch z q d (x,y)) = (a.seed x).val := h.profile.symm
  dsimp only
  rw [j]
  exact ⟨(a.seed x).neutral,moment_zero h,current h,actual h s⟩

end LaunchStress

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
