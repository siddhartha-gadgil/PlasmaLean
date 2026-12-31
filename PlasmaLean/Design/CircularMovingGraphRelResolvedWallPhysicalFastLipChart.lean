/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastLipAverage

/-! # Uniform regularity of the exact two-body lab marginal -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

namespace Momentum
open Isotropic
variable {ι E F G : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G]

open Rel.Kernel.Local Collision

namespace FamilyBound

variable {out : Space × Space → Bath.Direction → Space}
  {W : ι → ℝ → Space × Space → ℝ} {f g : ι → ℝ → Space → ℝ}

/-- The inverse lab coordinates and the Jacobian are smooth on the
entire fixed sampling domain. No rate parameter enters this estimate. -/
theorem sample (h : FamilyBound W) (a : ProductChart out) :
    FamilyBound (fun i t (x : Space × Space × Space) => a.sample (W i t) x.1 x.2) := by
  let y := fun x : Space × Space × Space => (x.2.2,x.1,x.2.1)
  have e : ContDiff ℝ 1 y := by unfold y; fun_prop
  have j := (a.smooth_jac.of_le (by simp : (1:ℕ∞ω) ≤ _)).comp e
  have k := (a.smooth_backward.of_le (by simp : (1:ℕ∞ω) ≤ _)).comp e
  exact (of_smooth j).mul (h.comp (of_smooth k))

theorem marginal (h : FamilyBound W) (a : ProductChart out)
    (c : ∀ i t, Continuous (W i t)) (m : ∀ i t, Function.support (W i t) ⊆ incomingBox) :
    FamilyBound (fun i t => a.marginal (W i t)) := by
  let X := fun i t (x : Space × Space × Space) => a.sample (W i t) x.1 x.2
  have v (i t) : a.marginal (W i t) =
      fun x => ∫ y in samples, X i t (x,y) * 1 ∂volume.prod angles := by
    funext x
    simp only [mul_one]
    exact a.sample_eq (c i t) (m i t) x
  simp only [v]
  exact (h.sample a).average samples_compact zero_le_one
    (fun _ _ _ => ae_of_all _ fun _ => le_of_eq (norm_one (α:=ℝ)))
    (fun i t _ x => ((a.sample_continuous (c i t) x).mul continuous_const).continuousOn.integrableOn_compact samples_compact)

theorem source (h : FamilyBound f) (k : FamilyBound g) (a : ProductChart out)
    (P : Reaction.Parameters) (c : ∀ i t, Continuous (f i t))
    (d : ∀ i t, Continuous (g i t)) :
    FamilyBound (fun i t => a.source P.c P.q (f i t) (g i t)) := by
  have b : FamilyBound (fun i t => pairDensity (scaledRate P.c P.q) (f i t) (g i t)) :=
    (of_smooth (scaled_smooth P)).mul
      ((h.comp (of_smooth contDiff_fst)).mul (k.comp (of_smooth contDiff_snd)))
  exact b.marginal a (fun i t => (scaled_smooth P).continuous.mul
    (((c i t).comp continuous_fst).mul ((d i t).comp continuous_snd)))
    (fun _ _ => pair_support _ _ _ _)

end FamilyBound

end Momentum

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
