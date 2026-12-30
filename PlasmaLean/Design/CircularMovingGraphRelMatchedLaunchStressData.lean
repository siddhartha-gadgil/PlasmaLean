/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceReady

/-! # Vector momentum and the full six-species stress row -/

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


def particleMomentum (F : PhasePoint → ℝ) :=
  ∫ y, F y • y.2 ∂Flight.Species.μ

def particleRow (F : PhasePoint → ℝ) (e : Space) :=
  ∫ y, (F y * ⟪e,y.2⟫) • V (masses y.1) y.2 ∂Flight.Species.μ

theorem velocity_continuous : Continuous (fun y : PhasePoint => V (masses y.1) y.2) := by
  rw [continuous_iff_continuousAt]
  intro y
  have j := (V_smooth (masses_pos y.1)).continuous.comp
    (continuous_snd (X:=Fin 6) (Y:=Space))
  apply j.continuousAt.congr
  filter_upwards [continuous_fst.continuousAt.eventually
    (isOpen_discrete {y.1} |>.mem_nhds rfl)] with z h
  change V (masses y.1) z.2 = V (masses z.1) z.2
  rw [show z.1 = y.1 from h]

theorem row_integrable (f : Flight.Species.Seed (charges q)) (e : Space) :
    Integrable (fun y => (f.val y * ⟪e,y.2⟫) • V (masses y.1) y.2) Flight.Species.μ :=
  ((f.cont.mul (continuous_const.inner continuous_snd)).smul
    velocity_continuous).integrable_of_hasCompactSupport f.compact.mul_right.smul_right

theorem row_pair (f : Flight.Species.Seed (charges q)) (e t : Space) :
    ⟪t,particleRow f.val e⟫ =
      ∫ y, f.val y * stressTest (masses y.1) e t y.2 ∂Flight.Species.μ := by
  rw [particleRow,← integral_inner (row_integrable f e)]
  apply integral_congr_ae
  filter_upwards with y
  rw [real_inner_smul_right,stressTest,Profile.speedVector,shellK,add_sub_cancel,V,Collision.H,mul_assoc]

theorem paired_integrable (f : Flight.Species.Seed (charges q)) (e t : Space) :
    Integrable (fun y => f.val y * stressTest (masses y.1) e t y.2) Flight.Species.μ := by
  have j : Continuous (fun y : PhasePoint => stressTest (masses y.1) e t y.2) := by
    have h : (fun y : PhasePoint => Profile.speedVector (masses y.1) y.2) =
        (fun y : PhasePoint => V (masses y.1) y.2) := by
      funext y
      rw [Profile.speedVector,shellK,add_sub_cancel,V,Collision.H]
    unfold stressTest
    exact (continuous_const.inner continuous_snd).mul
      (continuous_const.inner (h.symm ▸ velocity_continuous))
  exact (f.cont.mul j).integrable_of_hasCompactSupport f.compact.mul_right

end LaunchStress

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
