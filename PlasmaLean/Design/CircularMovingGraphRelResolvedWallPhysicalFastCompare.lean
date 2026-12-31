/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSpin
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularBarrier

/-! # Comparison with the damped launch for every small angular step -/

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
    {h : ∀ i, Measurable ((fun (i : Fin 6) (r : ℝ) => α i/r^3) i)}
    {κ : MaxwellGroup.Kernel} {p : 0 ≤ T} {D H : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T} {f : ℝ → Total}
variable {L K t V ε : ℝ}

def initialCost (x : Zone r c 1) (e : ℝ) (W : Data) (K V : ℝ) :=
  K * size (envelope x e W) + 1 + V

include l hp in
theorem spin_compare
    (j : Pulse a h masses masses_pos κ p D δ R x₀ u₀ u f)
    (k : Cost G (charges e) T ρ M N P L K) (g : 0 ≤ K)
    (pδ : 0 < δ) (b : 0 < ε) (v : 0 ≤ V)
    (ht : t ∈ Icc 0 T) (m : t ≤ 1) (s : 4*t*K ≤ 1)
    (z : ∀ s ∈ Icc 0 t, Truncated L (f s))
    (start : Bound (discrepancy f (launchTrial x e W α ε) 0) t)
    (w : ∀ s ∈ Ioo 0 t, Bound (Angular.advect e
      ((E κ p u).val s) ((B κ p D u).val s) (spin x e W α (s+ε))) V)
    (off : ∀ s : ℝ, 0 ≤ s → let n := fun (i : Fin 6) (r : ℝ) => α i/r^3
      Bound (jump n δ (spin x e W α (s+ε)) - Angular.speed x e W n (s+ε)) 1) :
    Bound (⇑(f t) - spin x e W α (t+ε)) (2*t+4*t*initialCost x e W K V) := by
  let χ := launchTrial x e W α ε
  have cc : 0 ≤ initialCost x e W K V := by
    have := size_nonneg (envelope x e W)
    unfold initialCost
    positivity
  have z₀ : discrepancy f χ t = ⇑(f t) - spin x e W α (t+ε) := by
    rw [discrepancy,show χ = launchTrial x e W α ε from rfl,launch_eval b t ⟨ht.1,m⟩]
  rw [← z₀]
  refine (pulse_compare (χ:=χ) j pδ (reference_smooth l hp empty_test b)
    (reference_compact l empty_test b _) g cc s ht ?_).mono ?_
  swap
  · exact add_le_add (mul_le_mul_of_nonneg_left start.le (by norm_num)) le_rfl
  intro y hy
  have yy := Ioo_subset_Ioo_right m hy
  have d := Sample.initial_square (j.evolution.box y (Ioo_subset_Icc_self (Ioo_subset_Ioo_right ht.2 hy)))
  have a' := collision_cost k g a d (z y (Ioo_subset_Icc_self hy))
    (spin_bound l hp (add_pos hy.1 b).le) y
  unfold χ
  rw [launch_defect l hp a b yy,discrepancy,launch_eval b y (Ioo_subset_Icc_self yy)]
  refine (((a'.add (off y hy.1.le)).sub (w y hy))).mono ?_
  unfold initialCost
  exact le_of_eq (by ring)

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
