/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastReaction

/-! # Pure angular time shift with no extra comparison forcing -/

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
variable {L K s V ε : ℝ}

theorem empty_test : TestProfile 0 :=
  ⟨fun _ => contDiff_const,HasCompactSupport.zero⟩

def launchTrial (x : Zone r c 1) (e : ℝ) (W : Data) (α : Fin 6 → ℝ) (ε : ℝ) :=
  testShift (spin x e W α) 0 ε

theorem launch_eval {ε : ℝ} (b : 0 < ε) (s : ℝ) (u : s ∈ Icc (0:ℝ) 1) :
    eval (launchTrial x e W α ε) s = spin x e W α (s+ε) := by
  rw [launchTrial,shift_eval _ _ b u,smul_zero,add_zero]

include l hp in
theorem launch_defect (a : Source (charges e) T ρ M N P G)
    (b : 0 < ε) (u : s ∈ Ioo (0:ℝ) 1) (D H : Flight.Field) (δ : ℝ) (f : ℝ → Total) :
    let n := fun (i : Fin 6) (r : ℝ) => α i/r^3
    let X := spin x e W α (s+ε)
    Angular.defect a n masses D H δ f (launchTrial x e W α ε) s =
      collision a s (f s) + (jump n δ X - Angular.speed x e W n (s+ε))
       - advect e (D.val s) (H.val s) X := by
  intro n X
  have z : advect e (D.val s) (H.val s) 0 = 0 := by
    funext z
    simp [Angular.advect,Angular.derivative,show Angular.slot 0 z.2.1 = fun _ => (0:ℝ) from rfl]
  rw [Angular.defect,launch_eval b s (Ioo_subset_Icc_self u)]
  have d := reference_stream l hp empty_test b u D H
  rw [launchTrial,d,z,smul_zero,add_zero,add_zero]
  unfold X spin n collision
  change ⇑(a.spatial s (f s) - ρ • f s) + _ - _ = _
  abel

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
