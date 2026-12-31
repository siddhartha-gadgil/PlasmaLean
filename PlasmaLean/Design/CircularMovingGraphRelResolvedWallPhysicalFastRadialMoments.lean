/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastTrial

/-! # Angular projection removes the dipole and the trace-free stress -/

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


open Resolved.Angular

private theorem vanishes {f : Space → ℝ} {k : Mode} (h : Pure k f) (j : Mode.scalar ≠ k)
    (r : ℝ) : part .scalar (fun p => r*f p) = 0 := by
  change part .scalar ((fun _ => r) * f) = 0
  rw [part_mul (fun _ _ _ => rfl),h.project,ite_eq_right j,mul_zero]

theorem tracefree_scalar (b : Space) : part .scalar (tracefree b) = 0 := by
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

  simp only [part_add,vanishes (pure_square 0) (by simp),vanishes (pure_square 1) (by simp),
    vanishes (pure_square 2) (by simp),
    vanishes (pure_mixed (i:=0) (j:=1) (by norm_num)) (by simp),
    vanishes (pure_mixed (i:=0) (j:=2) (by norm_num)) (by simp),
    vanishes (pure_mixed (i:=1) (j:=2) (by norm_num)) (by simp), add_zero]

theorem trace_scalar {ι : Type} [Fintype ι] (N : ℝ) (a : Space) (c : ι → ℝ) (b : ι → Space) :
    part .scalar (shape N a c b) = fun _ => N := by
  have h (s : Finset ι) : part .scalar (∑ k ∈ s, fun p => c k*tracefree (b k) p) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp [(pure_zero .scalar).project]
    | @insert i s n ih =>
      rw [Finset.sum_insert n,part_add,ih,add_zero]
      change part .scalar ((fun _ => c i) * tracefree (b i)) = 0
      rw [part_mul (fun _ _ _ => rfl),tracefree_scalar,mul_zero]
  have e : shape N a c b = (fun _ => N) + (fun p : Space => ⟪a,p⟫) +
      (∑ k, fun p => c k*tracefree (b k) p) := by
    funext p
    simp only [shape,tensor,Pi.add_apply,Finset.sum_apply]
  rw [e]

  simp only [part_add,h,(pure_const N).project,(pure_linear a).project]
  simp

theorem density_scalar {ι : Type} [Fintype ι] {μ : Measure Space} (F : Packet μ)
    (h : Invariant F.f) (d l N : ℝ) (a : Space) (c : ι → ℝ) (b : ι → Space) :
    part .scalar (Layer.density F d l N a c b) =
      fun p => d/l^3 * F.f (l⁻¹ • p) * N := by
  change part .scalar ((fun p => d/l^3*F.f (l⁻¹ • p)) *
    Angular.scale l⁻¹ (shape N a c b)) = _
  rw [part_mul (fun p q e => congrArg (d/l^3*·) (h _ _ (by rw [norm_smul,norm_smul,e]))),
    part_scale,trace_scalar]
  rfl

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
