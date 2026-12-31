/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastEnvelope

/-! # Uniform control of the collisional term at the initial layer -/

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

open MaxwellGroup Discrepancy.Comparison
variable {r : Preparation} {c e R₀ A Y : ℝ} {Ω : Set Space} {x : Zone r c 1} {W : Data}
    (l : SpatialLaunch x e R₀ A Y Ω W)
    {α : Fin 6 → ℝ} (hp : ∀ i, 0 ≤ α i)
variable {m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source (charges e) T ρ M N P G}
    {h : ∀ i, Measurable (fun r : ℝ => α i/r^3)}
    {κ : MaxwellGroup.Kernel} {p : 0 ≤ T} {D H : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T} {f : ℝ → Total}
variable {L K s V : ℝ}

theorem collision_cost (k : Cost G (charges e) T ρ M N P L K)
    (d : 0 ≤ K) (a : Source (charges e) T ρ M N P G)
    (m : MemLp (⇑x₀) 2 ν) (j : Truncated L x₀) {X : Phase → ℝ}
    (v : Bound X V) (s : ℝ) :
    Bound (collision a s x₀) (K*V+K*size (⇑x₀-X)) := by
  have z : Truncated L 0 :=
    (Lp.coeFn_zero ℝ 1 ν).mono fun _ e _ => e
  have o : MemLp (⇑(0 : Total)) 2 ν :=
    (MemLp.zero : MemLp (fun _ => (0:ℝ)) 2 ν).ae_eq (Lp.coeFn_zero ℝ 1 ν).symm
  have u := k a s x₀ 0 m o j z
  have q : collision a s 0 =ᵐ[ν] 0 := by
    have b : a.spatial s 0 = 0 := by simp [Source.spatial,RelFiber.lift]
    rw [collision,b,smul_zero,sub_zero]
    exact Lp.coeFn_zero ℝ 1 ν
  have r : ⇑x₀-⇑(0:Total) =ᵐ[ν] ⇑x₀ := by
    filter_upwards [Lp.coeFn_zero ℝ 1 ν] with y e
    simp only [Pi.sub_apply,e,Pi.zero_apply,sub_zero]
  have w := v.add (self_bound (m.sub v.mem))
  rw [show X + (⇑x₀-X) = ⇑x₀ by abel] at w
  have i := u.congr (G:=collision a s x₀) (by
    filter_upwards [q] with y e
    simp only [Pi.sub_apply,e,Pi.zero_apply,sub_zero])
  apply i.mono
  rw [size,eLpNorm_congr_ae r,← mul_add]
  exact mul_le_mul_of_nonneg_left w.le d

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
