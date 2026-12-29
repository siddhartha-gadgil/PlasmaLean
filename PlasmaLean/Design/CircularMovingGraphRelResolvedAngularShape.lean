/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularPolynomials

/-! # Exact sector decomposition for the matched radial packets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {f g : Space → ℝ} {k : Mode} {θ : ℝ} {p : Space}


theorem Split.left (h : Split f) (c : ℝ) : Split (fun p => c*f p) :=
  h.weight (g:=fun _ => c) fun _ _ _ => rfl

theorem split_tracefree (b : Space) : Split (tracefree b) := by
  have e : tracefree b =
      (fun p => (b 0)^2*square 0 p) +
      (fun p => (b 1)^2*square 1 p) +
      (fun p => (b 2)^2*square 2 p) +
      (fun p : Space => (2*b 0*b 1)*(p 0*p 1)) +
      (fun p : Space => (2*b 0*b 2)*(p 0*p 2)) +
      (fun p : Space => (2*b 1*b 2)*(p 1*p 2)) := by
    funext p
    simp [tracefree,square,EuclideanSpace.real_norm_sq_eq,PiLp.inner_apply,Fin.sum_univ_three]
    ring
  rw [e]
  refine Split.add (Split.add (Split.add (Split.add (Split.add ?_ ?_) ?_) ?_) ?_) ?_
  · exact (pure_square 0).split.left _
  · exact (pure_square 1).split.left _
  · exact (pure_square 2).split.left _
  · exact (pure_mixed (i:=0) (j:=1) (by decide)).split.left _
  · exact (pure_mixed (i:=0) (j:=2) (by decide)).split.left _
  exact (pure_mixed (i:=1) (j:=2) (by decide)).split.left _

theorem split_shape {ι : Type} [Fintype ι] (N : ℝ) (a : Space) (c : ι → ℝ) (b : ι → Space) :
    Split (shape N a c b) := by
  have i := split_sum Finset.univ (fun k p => c k*tracefree (b k) p)
    (fun k => (split_tracefree (b k)).left (c k))
  have e : shape N a c b = (fun _ => N) + (fun p : Space => ⟪a,p⟫) +
      (∑ k, fun p => c k*tracefree (b k) p) := by
    funext p
    simp only [shape,tensor,Pi.add_apply,Finset.sum_apply]
  rw [e]
  exact ((pure_const N).split.add (pure_linear a).split).add i

theorem split_density {ι : Type} [Fintype ι] {μ : Measure Space} (F : Packet μ)
    (h : Invariant F.f) (d l N : ℝ) (a : Space) (c : ι → ℝ) (b : ι → Space) :
    Split (Layer.density F d l N a c b) := by
  exact ((split_shape N a c b).scale l⁻¹).weight
    (g:=fun p => d/l^3*F.f (l⁻¹ • p))
    (fun p q e => congrArg (d/l^3*·) (h _ _ (by rw [norm_smul,norm_smul,e])))

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
