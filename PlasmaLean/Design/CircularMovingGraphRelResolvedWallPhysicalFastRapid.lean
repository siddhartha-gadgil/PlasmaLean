/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastAfter
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastDriveBound

/-! # Strong high-scattering estimate with the physical force fields retained -/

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
theorem rapid (C R : ℝ) (p : 0 ≤ T)
    (k : Cost G (charges e) T ρ M N P L K) (g : 0 ≤ K)
    (pτ : τ ∈ Ioc (0:ℝ) T) (y : 0 < η)
    (c : RadialTrial χ) (start : Bound (eval χ 0 - radialSeed x e W) η)
    (j : ∀ t ∈ Icc 0 T, Truncated L (c.test.density t))
    (err : ∀ (a : Source (charges e) T ρ M N P G) t, t ∈ Ioo 0 T →
      Bound (collision a t (c.test.density t) - timeSlope χ t) η) :
    ∀ᶠ α : Fin 6 → ℝ in atTop, ∀ᶠ δ : ℝ in 𝓝[>] 0,
    ∀ {a : Source (charges e) T ρ M N P G}
      {h : ∀ i, Measurable ((fun (i : Fin 6) (r : ℝ) => α i/r^3) i)}
      {κ : MaxwellGroup.Kernel} {D : Flight.Field} {x₀ : Total} {u₀ : MaxwellGroup.State}
      {u : MaxwellGroup.History T} {f : ℝ → Total},
    Pulse a h masses masses_pos κ p D δ R x₀ u₀ u f →
      ⇑x₀ =ᵐ[ν] launch x e W →
      FieldsAt (E κ p u) (B κ p D u) C T →
      (∀ s ∈ Icc 0 T, Truncated L (f s)) →
      ∀ t ∈ Icc τ T, Bound (discrepancy f χ t) (η * factor₂ K T) := by
  obtain ⟨s,h₀,d⟩ := after l C R p k g pτ y c start
  obtain ⟨N',pn,h'⟩ := c.drive_bound masses (charges e) masses_pos C
  obtain ⟨J,_,m⟩ := cheap y pn
  filter_upwards [d,eventually_ge_atTop (fun _ : Fin 6 => J)] with α ht ha
  filter_upwards [self_mem_nhdsWithin,ht,m] with δ pδ enter drive
    a h κ D x₀ u₀ u f pulse eq b z t ht
  have v := enter pulse eq b z
  refine estimate pulse c pδ k g y.le z j (err a) ?_
    h₀.1.le (h₀.2.trans ht.1) ht.2 v
  intro s hs
  have i := b s (Ioo_subset_Icc_self hs)
  have u' := h' _ _ s i.1 i.2
  exact drive α ha h _ (c.dipole _ _ _ _ _) u'.1 u'.2

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
