/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularKickStreaming

/-! # The regular transport response equals a velocity-stress divergence and a Lorentz term -/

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

def stress (b : Mixture) (Y : Data) (e x : Space) :=
  row b (Y.scale x) (Y.pressure x) (Y.stress x) e

def response (b : Mixture) (Y : Data) (B : Space → Space) (x e : Space) :=
  ZB b (Y.scale x) * ⟪Fields.cross (Y.current x) (B x),e⟫ - fieldDiv (stress b Y e) x

variable {R K : ℝ} {Ω : Set Space} {Y : Data}
    (d : SpatialLaunch z q R C K Ω Y)

include d

theorem moment_eq (h : ∀ x, 0 < Y.scale x)
    (s : ∀ x e t, ⟪Y.stress x e,t⟫ = ⟪e,Y.stress x t⟫) (e : Space) :
    moment (launch z q Y) (streamRow q e) =
      fun y => q • stress (calibrated z) Y e y := by
  funext y
  have g : (fun p => launch z q Y (y,p)) = (d.seed y).val := (d.prepared y).profile.symm
  unfold moment
  simp_rw [show ∀ p, launch z q Y (y,p) = (d.seed y).val p from congrFun g]
  exact streamRow_eq (d.prepared y) (h y) (s y) e


omit d in
theorem div_scale (q : ℝ) (G : Space → Space) (x : Space) :
    fieldDiv (fun y => q • G y) x = q * fieldDiv G x := by
  by_cases g : q = 0
  · simp [g,fieldDiv,divOp]
  let := invertibleOfNonzero g
  change divOp (fderiv ℝ (q • G) x) = _
  rw [fderiv_const_smul_of_invertible q]
  exact map_smul RelBackground.traceMap q (fderiv ℝ G x)

theorem transport (h : ∀ x, 0 < Y.scale x)
    (s : ∀ x e t, ⟪Y.stress x e,t⟫ = ⟪e,Y.stress x t⟫) (B : Space → Space) (x e : Space) :
    (∫ p, -(advect q 0 B (launch z q Y) (x,p) * mobility q e p) ∂Flight.Species.μ) =
      q * response (calibrated z) Y B x e := by
  have a : TestProfile (launch z q Y) :=
    ⟨fun i => (d.smooth i).smooth.of_le (by simp),d.compact⟩
  have w : (fun p => launch z q Y (x,p)) = (d.seed x).val := (d.prepared x).profile.symm
  have t : ⟪Y.current x,Fields.cross (B x) e⟫ = ⟪Fields.cross (Y.current x) (B x),e⟫ :=
    (real_inner_comm _ _).trans (spin_cycle (B x) (Y.current x) e).symm |>.trans
      (real_inner_comm _ _)
  rw [integral_neg,advect_integral a _ _ _ w,field (d.prepared x) (h x),t,
    moment_eq d h s,div_scale,response]
  ring

end Resolved.Onset.Velocity

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
