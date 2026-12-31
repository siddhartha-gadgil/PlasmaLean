/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRadialIntegral

/-! # Neutral radial seeds on every spatial fiber -/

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


theorem projection_neutral {e : ℝ} (f : Species.Seed (charges e))
    {g : Species.Momentum → ℝ} (c : Continuous g) (k : HasCompactSupport g)
    (u : ∀ i p, g (i,p) = part .scalar (fun q => f.val (i,q)) p) :
    (∫ y, g y * charges e y.1 ∂Species.μ) = 0 := by
  have b : Continuous (fun y : Species.Momentum => charges e y.1) :=
    (continuous_of_discreteTopology : Continuous (charges e)).comp continuous_fst
  have hg : Integrable (fun y => g y * charges e y.1) Species.μ :=
    (c.mul b).integrable_of_hasCompactSupport k.mul_right
  have hf : Integrable (fun y => f.val y * charges e y.1) Species.μ :=
    (f.cont.mul b).integrable_of_hasCompactSupport f.compact.mul_right
  rw [← f.neutral,integral_prod _ hg,integral_prod _ hf,
    integral_count,integral_count]
  refine Finset.sum_congr rfl fun i _ => ?_
  have l : Continuous (fun p => f.val (i,p)) := f.cont.comp (continuous_const.prodMk continuous_id)
  have m : HasCompactSupport (fun p => f.val (i,p)) := by
    refine HasCompactSupport.intro (f.compact.isCompact.image continuous_snd) ?_
    exact fun p h => by_contra fun n => h ⟨(i,p),subset_tsupport _ n,rfl⟩
  simp only [u,integral_mul_const,scalar_integral (l.integrable_of_hasCompactSupport m)]

variable {a : Preparation} {c e R C K : ℝ} {Ω : Set Space}
    {x : Zone a c 1} {D : Data}

/-- The scalar projection is admissible for exactly the same phase and momentum bounds. -/
theorem radial_seed (l : SpatialLaunch x e R C K Ω D) (z : Space) :
    ∃ f : Species.Seed (charges e), (∀ y, f.val y = radialSeed x e D (z,y)) ∧
      (∀ i, ContDiff ℝ 1 (fun p => f.val (i,p))) ∧
      (∀ i p u, ‖p‖ = ‖u‖ → f.val (i,p) = f.val (i,u)) ∧
      (∀ y, y.2 ∉ closedBall (0:Space) R → f.val y = 0) ∧
      (∀ y, f.val y ≤ C*K) := by
  let g := fun y : Species.Momentum => radialSeed x e D (z,y)
  have sm (i) : ContDiff ℝ 1 (fun p => g (i,p)) :=
    let a := (piece_smooth l .scalar i).comp (show ContDiff ℝ ∞ (fun p : Space => (z,p)) by fun_prop)
    a.of_le (by simp)
  have c : Continuous g := continuous_prod_of_discrete_left.mpr fun i => (sm i).continuous
  have off (y : Species.Momentum) (u : y.2 ∉ closedBall (0:Space) R) : g y = 0 := by
    obtain ⟨_,_,s⟩ := piece_ball l
    exact by_contra fun h => u (mem_closedBall_zero_iff.mpr (s .scalar y.1 z y.2 h).2)
  have k : HasCompactSupport g := HasCompactSupport.intro
    (isCompact_univ.prod (isCompact_closedBall 0 R))
    fun y u => off y fun a => u ⟨mem_univ _,a⟩
  have b (y : Species.Momentum) : g y ∈ Icc (0:ℝ) (C*K) :=
    scalar_bounds (launch_split x e D z y.1) (fun p => l.cap (z,y.1,p)) y.2
  have n := projection_neutral (l.seed z) c k (fun i p => by
    rw [(l.prepared z).profile]
    rfl)
  exact ⟨⟨g,c,k,fun y => (b y).1,n⟩,fun _ => rfl,sm,
    fun i => spherical x e D z i,off,fun y => (b y).2⟩

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
