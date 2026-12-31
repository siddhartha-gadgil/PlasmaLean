/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNear

/-! # High-scattering entry into a radial comparison regime -/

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
variable {χ : Weight} {L K η τ : ℝ}

include l in
theorem after (C R : ℝ) (p : 0 ≤ T)
    (k : Cost G (charges e) T ρ M N P L K) (g : 0 ≤ K)
    (u₀ : τ ∈ Ioc (0:ℝ) T) (y : 0 < η)
    (c : RadialTrial χ) (start : Bound (eval χ 0 - radialSeed x e W) η) :
    ∃ t ∈ Ioc (0:ℝ) τ, ∀ᶠ α : Fin 6 → ℝ in atTop,
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
    ∀ {a : Source (charges e) T ρ M N P G}
      {h : ∀ i, Measurable ((fun (i : Fin 6) (r : ℝ) => α i/r^3) i)}
      {κ : MaxwellGroup.Kernel} {D : Flight.Field} {x₀ : Total} {u₀ : MaxwellGroup.State}
      {u : MaxwellGroup.History T} {f : ℝ → Total},
    Pulse a h masses masses_pos κ p D δ R x₀ u₀ u f →
      ⇑x₀ =ᵐ[ν] launch x e W →
      FieldsAt (E κ p u) (B κ p D u) C T →
      (∀ s ∈ Icc 0 T, Truncated L (f s)) →
      Bound (discrepancy f χ t) (3*η) := by
  obtain ⟨V,v,d⟩ := spin_advect l C
  have z (b : ℝ) {c : ℝ} (w : 0 < c) : ∀ᶠ t : ℝ in 𝓝[>] 0, t*b ≤ c := by
    have u := (tendsto_id.mono_left
      (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))).mul_const b
    rw [zero_mul] at u
    exact u.eventually (ge_mem_nhds w)
  obtain ⟨t,ht,e,f₁,f₂,r⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT u₀.1)).and
    ((eventually_mem_set.mpr (Ioc_mem_nhdsGT one_pos)).and
    ((z (4*K) one_pos).and ((z (3+4*initialCost x e W K V) (half_pos y)).and
    ((eval_near c.test 0 y).filter_mono nhdsWithin_le_nhds))))).exists
  refine ⟨t,ht,?_⟩
  have ht' : t ∈ Ioc (0:ℝ) T := ⟨ht.1,ht.2.trans u₀.2⟩
  have q : 4*t*K ≤ 1 := by linarith only [f₁]
  filter_upwards [spin_strong l (half_pos y) ht.1,eventually_ge_atTop (0:Fin 6 → ℝ)]
    with α j n
  filter_upwards [early (R:=R) (p:=p) l n k g d v ht' e.2 q]
    with δ j₀ a h κ D x₀ u₀ u f pulse eq b s
  have m := j₀ pulse eq (fun x h => b x (Icc_subset_Icc_right ht'.2 h))
    (fun x h => s x (Icc_subset_Icc_right ht'.2 h))
  have o := ((m.mono f₂).add j).sub (r.add start)
  rw [sub_add_sub_cancel,sub_add_sub_cancel,sub_sub_sub_cancel_right] at o
  exact o.mono (le_of_eq (by ring))

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
