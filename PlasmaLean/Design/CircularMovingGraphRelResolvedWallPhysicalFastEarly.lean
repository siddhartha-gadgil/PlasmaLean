/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCollapse

/-! # Removing the angular initial layer with a uniform short-time estimate -/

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
variable {L K t V C : ℝ}

def FieldsAt (D H : Flight.Field) (C T : ℝ) :=
  ∀ t ∈ Icc (0:ℝ) T, (∀ x, ‖D.val t x‖ ≤ C) ∧ (∀ x, ‖H.val t x‖ ≤ C)

def SpinDrift (x : Zone r c 1) (e : ℝ) (W : Data) (C V : ℝ) :=
  ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → ∀ s > (0:ℝ), ∀ D H : Space → Space,
    Continuous D → Continuous H → (∀ x, ‖D x‖ ≤ C) → (∀ x, ‖H x‖ ≤ C) →
    Bound (Angular.advect e D H (spin x e W α s)) V

theorem space_cont (D : Flight.Field) (t : ℝ) : Continuous (D.val t) :=
  D.cont.comp (show Continuous (fun z : Space => (t,z)) by fun_prop)

include l hp in
theorem early (k : Cost G (charges e) T ρ M N P L K) (g : 0 ≤ K)
    (d : SpinDrift x e W C V) (v : 0 ≤ V)
    (ht : t ∈ Ioc 0 T) (m : t ≤ 1) (s : 4*t*K ≤ 1) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
    ∀ {a : Source (charges e) T ρ M N P G}
      {h : ∀ i, Measurable ((fun (i : Fin 6) (r : ℝ) => α i/r^3) i)}
      {κ : MaxwellGroup.Kernel} {D : Flight.Field} {x₀ : Total} {u₀ : MaxwellGroup.State}
      {u : MaxwellGroup.History T} {f : ℝ → Total},
    Pulse a h masses masses_pos κ p D δ R x₀ u₀ u f →
      ⇑x₀ =ᵐ[ν] launch x e W →
      FieldsAt (E κ p u) (B κ p D u) C t →
      (∀ s ∈ Icc 0 t, Truncated L (f s)) →
      Bound (⇑(f t) - spin x e W α t) (t*(3+4*initialCost x e W K V)) := by
  obtain ⟨ε,b,r,r'⟩ := endpoint_shift l hp one_pos ht.1 one_pos
  rw [mul_one] at r r'
  filter_upwards [self_mem_nhdsWithin,mismatch_near l hp b.1 one_pos]
    with δ pδ a' a h κ D x₀ u₀ u f j m₀ r₁ z
  have u₁ : Bound (discrepancy f (launchTrial x e W α ε) 0) t := by
    rw [discrepancy,launch_eval b.1 0 (left_mem_Icc.mpr zero_le_one),j.initial,zero_add]
    exact r.swap.congr (m₀.symm.sub (EventuallyEq.refl _ _))
  have w (y : ℝ) (hy : y ∈ Ioo 0 t) :
      Bound (Angular.advect e ((E κ p u).val y) ((B κ p D u).val y)
        (spin x e W α (y+ε))) V := by
    have w := r₁ y (Ioo_subset_Icc_self hy)
    exact d _ hp _ (add_pos hy.1 b.1) _ _
      (space_cont (E κ p u) y)
      (space_cont (B κ p D u) y) w.1 w.2
  have o := (spin_compare l hp j k g pδ b.1 v (Ioc_subset_Icc_self ht) m s z u₁ w a').add r'
  rw [sub_add_sub_cancel] at o
  exact o.mono (le_of_eq (by ring))

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
