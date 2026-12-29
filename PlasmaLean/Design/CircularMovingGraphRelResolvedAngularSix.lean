/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTensor

/-! # The velocity responses as six-species moment tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Resolved.Onset.Velocity
open Flight.Species Kernel
variable {l : ℝ}

open Average InnerProductSpace
variable {q P Rₘ C : ℝ} {j : Space} {S : Space →ₗ[ℝ] Space}
  {a : Preparation} {c N : ℝ} {z : Zone a c N}
  {f : Flight.Species.Seed (charges q)}


abbrev CellTest := Fin 6 → Space → ℝ

def test (F : PhasePoint → ℝ) (g : CellTest) :=
  ∫ p, F p * g p.1 p.2 ∂Flight.Species.μ

theorem test_integrable (f : Flight.Species.Seed (charges q))
    {g : CellTest} (c : ∀ i, Continuous (g i)) :
    Integrable (fun p => f.val p * g p.1 p.2) Flight.Species.μ :=
  (f.cont.mul (continuous_prod_of_discrete_left.mpr c)).integrable_of_hasCompactSupport
    f.compact.mul_right

theorem three (h : Prepared z q l P Rₘ C j S f)
    {g : CellTest} (c : ∀ i, Continuous (g i)) :
    let b := (calibrated z).profile q l P j S
    test f.val g =
      (∫ p, b.D p * g 0 p) + (∫ p, b.T p * g 1 p) + (∫ p, b.E p * g 2 p) := by
  rw [test,integral_prod _ (test_integrable f c),integral_count,h.profile]
  simp [Fin.sum_univ_succ,Densities.val,add_assoc]

def pair (q : ℝ) (e t : Space) (i : Fin 6) (p : Space) :=
    charges q i * (⟪e,V (masses i) p⟫ * ⟪t,V (masses i) p⟫)

theorem pair_cont (q : ℝ) (e t : Space) (i : Fin 6) : Continuous (pair q e t i) :=
  continuous_const.mul ((continuous_const.inner (V_smooth (masses_pos _)).continuous).mul
    (continuous_const.inner (V_smooth (masses_pos _)).continuous))

def fieldTest (q : ℝ) (e : Space) (i : Fin 6) (p : Space) :=
    charges q i ^ 2 * (⟪e,V (masses i) p⟫ / Collision.H (masses i) p)

theorem fieldTest_cont (q : ℝ) (e : Space) (i : Fin 6) : Continuous (fieldTest q e i) :=
  continuous_const.mul ((continuous_const.inner (V_smooth (masses_pos _)).continuous).div
    (by unfold Collision.H; fun_prop) fun _ => (Collision.H_pos (masses_pos _) _).ne')

end Resolved.Onset.Velocity

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
