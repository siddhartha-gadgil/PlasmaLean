/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastLipReference

/-! # Uniform momentum bound for the angularly averaged launch -/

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

open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Mollifier
open Pulse.Exterior

variable {τ β e K₀ w Λ c L F : ℝ} {v : Device τ β} {u : Traces v}
    {J : Gaps u} {x : Zone v.a c 1} {b : Family J x e K₀ 10} {W : Set Space}
    {S : ℝ → Ray.MatrixField}


theorem seed_bound (d : Loaded b W S w Λ) (j : Fin 6) :
    Momentum.FamilyBound (fun z (_ : ℝ) p =>
      radialSeed x e (J.state w Λ (S (w/Λ))) (z,j,p)) := by
  let a := J.state w Λ (S (w/Λ))
  let g := fun y : Space × Space => piece x e a .scalar j y.1 y.2
  obtain ⟨A,h⟩ := (piece_compact d.profile.data .scalar j).exists_bound_of_continuous
    (piece_smooth d.profile.data .scalar j).continuous
  obtain ⟨B,p⟩ := piece_lipschitz d.profile.data .scalar j
  refine fun _ => ⟨max A (B:ℝ),le_max_of_le_right B.coe_nonneg,?_⟩
  intro z t ht x _
  refine ⟨(h (z,x)).trans (le_max_left ..),?_⟩
  intro y _
  have w : ‖g (z,x)-g (z,y)‖ ≤ B * ‖x-y‖ := by
    simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
      max_eq_right (norm_nonneg _)] using p.norm_sub_le (z,x) (z,y)
  exact w.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))

/-- The actual radial cells can be chosen simultaneously at all
spatial positions with a uniform first momentum derivative. -/
theorem uniform_reference (d : Loaded b W S w Λ) (ql : b.Q ≤ L)
    (hi : Rel.Collision.A+7000 ≤ F) :
    ∃ Y : Space → Pulse.Exterior.Profile, ∃ V : Space → ℝ → Cell, (∀ z, ReferenceCell v.a (Sensors.radial _ b.box F hi) b.P 10 L (Y z) (V z)) ∧
      (∀ z y, value (Y z) 0 y = radialSeed x e (J.state w Λ (S (w/Λ))) (z,y)) ∧
      (∀ z i t, t ∈ Icc (0:ℝ) 10 → ∀ p, b.Q < ‖p‖ → Y z i (t,p) = 0) ∧
      ∃ B ≥ (0:ℝ), ∀ z i t, t ∈ Icc (0:ℝ) 10 → ∀ p : Space,
        ‖fderiv ℝ (fun x => Y z i (t,x)) p‖ ≤ B := by
  let C := Sensors.radial _ b.box F hi
  let U := fun z i p => radialSeed x e (J.state w Λ (S (w/Λ))) (z,i,p)
  obtain ⟨u,l,_,_,_,p,_,m,_⟩ := b.compatible
  have r : b.Rₘ ≤ b.Q := l.trans m
  obtain ⟨a⟩ := b.source F hi
  have tr (z : Space) : ∃ V, Isotropic.Track v.a.p C b.P b.Q (U z) V := by
    obtain ⟨f,h,sm,inv,cap,box⟩ := radial_seed d.profile.data z
    have e : U z = fun i p => f.val (i,p) := funext fun i => funext fun p => (h (i,p)).symm
    rw [e]
    exact Isotropic.track f sm inv
      (fun y n => cap y fun t => n (closedBall_subset_closedBall r t))
      (fun y => (box y).trans u) le_rfl a
  choose V t using tr
  have w₀ := Isotropic.windows _ b.box F hi
  choose Y g y cap using fun z =>
    Isotropic.assemble (a:=v.a) (t z) (p.le.trans m) ql ((t z).six w₀)
  exact ⟨Y,V,g,fun z j => y z j.1 j.2,cap,
    Momentum.gradients t (seed_bound d) g w₀ cap⟩

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
