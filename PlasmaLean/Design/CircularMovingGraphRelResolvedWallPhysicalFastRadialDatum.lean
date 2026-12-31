/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRadialInitial
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRadialSeed

/-! # Compact data and spatial modulus at the actual launch -/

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


variable {a : Preparation} {c e R C K : ℝ} {Ω : Set Space}
    {x : Zone a c 1} {D : Data}

theorem radial_datum (l : SpatialLaunch x e R C K Ω D) :
    ∃ A : ℝ, Datum (radialSeed x e D) (ball 0 A) R (C*K) := by
  obtain ⟨A,_,b⟩ := piece_ball l
  refine ⟨A+1,?_,?_,?_,?_⟩
  · let k := fun j : Fin 6 × Space × Space => piece x e D .scalar j.1 j.2.1 j.2.2
    have c : Continuous k := continuous_prod_of_discrete_left.mpr
      fun i => (piece_smooth l .scalar i).continuous
    have b := c.comp (show Continuous (fun z : Phase => (z.2.1,z.1,z.2.2)) by fun_prop)
    exact b
  · rintro ⟨z,i,p⟩
    have j := scalar_bounds (launch_split x e D z i) (fun u => l.cap (z,i,u)) p
    exact (abs_of_nonneg j.1).trans_le j.2
  · rintro ⟨z,i,p⟩ h
    obtain ⟨u,y⟩ := b .scalar i z p h
    exact ⟨mem_ball_zero_iff.mpr (lt_of_le_of_lt u (lt_add_one _)),y⟩
  intro u p
  have w : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i : Fin 6, ∀ z j : Space, z ∈ ball j d →
      ∀ y : Space, |piece x e D .scalar i z y - piece x e D .scalar i j y| ≤ u := by
    rw [eventually_all]
    intro i
    obtain ⟨B,m⟩ := piece_lipschitz l .scalar i
    obtain ⟨δ,t,r⟩ := Metric.uniformContinuous_iff.mp m.uniformContinuous u p
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds t)] with d h z j s y
    have q : dist (z,y) (j,y) < δ := by
      rw [Prod.dist_eq,dist_self]
      exact max_lt ((mem_ball.mp s).trans h) t
    simpa only [Real.dist_eq] using (r q).le
  have m : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨d,r,j⟩ := (m.and w).exists
  exact ⟨d,r,fun z b h y => j y.1 z b h y.2⟩

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
