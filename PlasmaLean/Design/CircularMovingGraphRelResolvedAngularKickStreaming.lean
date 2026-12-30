/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularKickIntegral

/-! # Streaming in the first-current moment is divergence of the corrected tensor -/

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

open Angular RelBackground
variable {F : Flight.Species.Phase → ℝ} {G : Flight.Species.Momentum → Space}


open Vacuum

def streamRow (q : ℝ) (e : Space) (p : Flight.Species.Momentum) :=
  mobility q e p • V (masses p.1) p.2

theorem streamRow_cont (q : ℝ) (e : Space) :
    Continuous (streamRow q e) :=
  (mobility_cont q e).smul LaunchStress.velocity_continuous

theorem streamRow_int (f : Flight.Species.Seed (charges q)) (e : Space) :
    Integrable (fun p => f.val p • streamRow q e p) Flight.Species.μ :=
  (f.cont.smul (streamRow_cont q e)).integrable_of_hasCompactSupport f.compact.smul_right

theorem streamRow_eq (h : Prepared z q l P Rₘ C j S f) (p : 0 < l)
    (s : ∀ e t, ⟪S e,t⟫ = ⟪e,S t⟫) (e : Space) :
    (∫ y, f.val y • streamRow q e y ∂Flight.Species.μ) =
      q • row (calibrated z) l P S e := by
  apply ext_inner_left ℝ
  intro t
  rw [real_inner_smul_right,real_inner_comm (row (calibrated z) l P S e) t,← bilinear h p s,
    ← integral_inner (streamRow_int f e),test]
  apply integral_congr_ae
  filter_upwards with m
  rw [streamRow,real_inner_smul_right,real_inner_smul_right,mobility,pair]
  ring


theorem advection (q : ℝ) (x e : Space) (B : Space → Space) (p : Flight.Species.Momentum) :
    advect q 0 B F (x,p) * mobility q e p =
      derivative F (x,p) (streamRow q e p,0) + turned F q x (B x) e p := by
  have t : drift q 0 B (x,p) =
      (V (masses p.1) p.2,0) + ((0:Space),kick q (B x) p) := by
    simp [Angular.drift,kick]
  have u : (streamRow q e p,(0:Space)) =
      mobility q e p • (V (masses p.1) p.2,(0:Space)) := by
    rw [Prod.smul_mk,smul_zero,streamRow]
  rw [advect,t,map_add,u,map_smul,smul_eq_mul,turned]
  ring

theorem advect_integral (a : TestProfile F) (x e : Space) (B : Space → Space)
    (w : (fun y => F (x,y)) = f.val) :
    (∫ p, advect q 0 B F (x,p) * mobility q e p ∂Flight.Species.μ) =
      fieldDiv (moment F (streamRow q e)) x -
      test f.val (fieldTest q (Fields.cross (B x) e)) := by
  simp_rw [advection q x e B]
  have d : Continuous (fun p => (streamRow q e p,(0:Space))) :=
    (streamRow_cont _ _).prodMk continuous_const
  rw [integral_add (partial_integrable a x d) (turned_int a _ _ _ _),
    turned_integral a _ _ _ _ w,moment_div a (streamRow_cont q e),sub_eq_add_neg]

end Resolved.Onset.Velocity

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
