/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeRemoveProfile

/-! # Uniform wedge law including the ballistic slot -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Remove

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {r : Realization T e M P D Z L d par angle H l r₀}
    {i : Fin 6} {α R ε h B : ℝ} {K : Set Space}
    {ψ : ℝ × Space → ℝ}


theorem neutral_action (r : Realization T e M P D Z L d par angle H l r₀)
    (i : Fin 6) (q : charges e i = 0) (a : 0 < ε) (z : Domain) :
    action (planar r i) (diffusive (angle i)) (radialWeight ε) z = 0 := by
  let f := fun p : Space => w ε ‖p‖
  have c : ContDiff ℝ ∞ f := by
    have v : ContDiff ℝ ∞ (fun p : Space => ε^2 + ‖p‖^2) :=
      contDiff_const.add (contDiff_norm_sq ℝ)
    exact v.inv fun p => by dsimp; positivity
  have d : fderiv ℝ (radialWeight ε) z = (fderiv ℝ f (proj z)).comp proj :=
    (((c.differentiable (by simp) _).hasFDerivAt).comp z proj.hasFDerivAt).fderiv
  have n : proj (1,planar r i z) = 0 := by
    change charges e i • _ = (0:Space)
    rw [q,zero_smul]
  have j (u : Fin 3) : AngleTest.curve (sliceP (radialWeight ε) z) u z.2.2 =
      fun _ => f z.2.2 := by
    funext t
    exact congrArg (w ε) ((axisRotation u t).norm_map z.2.2)
  rw [action,d,ContinuousLinearMap.comp_apply,n,map_zero]
  simp [diffusive,AngleTest.lap,j]

namespace Profile

def constant (v : Profile r i R) : ℝ :=
  match v with
  | .charged _ s => |2*s.cut.bound|
  | .neutral _ => 0

theorem m23 (v : Profile r i R) (a : 0 < ε) (b : ε ≤ 1) (p : 0 < h) (q : h ≤ ε)
    (z : Domain) (t : z.1 ∈ Icc 0 T) (j : |z.2.1 2| < z.1)
    (u : z.2.2 ≠ 0) (y : ‖z.2.2‖ ≤ R) :
    |action (planar r i) (diffusive (angle i)) (v.weight ε h) z| ≤
      v.constant * w ε ‖z.2.2‖ := by
  cases v with
  | charged _ s =>
    exact (planar_m23 s a b p q z t j u y).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Compensated.wp _ _))
  | neutral x =>
    simp only [weight,constant,neutral_action r i x a,abs_zero,zero_mul,le_refl]

end Profile

end Wedge.Remove
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
