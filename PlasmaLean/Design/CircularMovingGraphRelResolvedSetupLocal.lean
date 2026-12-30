/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSetupChannels
public import PlasmaLean.Design.CircularMovingGraphRelResolvedProfile
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMeans

/-! # The kinetic budget at every matched launch point -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved.Setup
open Mild Rel.Transfer PhotonCost Mollifier
open Rel.Kernel.Local.Reaction (species_ae)

variable {a : Preparation} {c d l P q Rₘ C : ℝ} {J : Space}
    {S : Space →ₗ[ℝ] Space} {z : Zone a c d}
    {f : Flight.Species.Seed (charges q)} {u : Cell}

theorem prepared (h : Prepared z q l P Rₘ C J S f)
    (ha : a.Sharp) (hl : l ∈ Ioc (0:ℝ) 1)
    (e : ∀ᵐ y ∂Flight.Species.μ, u y = f.val y) : Reading u := by
  have m : 0 ≤ rawCount u 2 := by
    apply integral_nonneg_of_ae
    filter_upwards [species_ae e 2] with p i
    rw [i]
    exact f.nonneg _
  rw [h.profile] at e
  obtain ⟨d₀,t₀,e₀⟩ := counts e
  obtain ⟨d₁,t₁,e₁⟩ := h.physical.moments.counts
  have j := e₀.trans e₁
  obtain ⟨r,r'⟩ := heats e
  refine ⟨m,?_,?_,empty_count e,r,?_⟩
  · rw [j,d₀,d₁]
  · rw [j,t₀,t₁]
  rw [r',j]
  rw [j] at m
  apply le_trans (three z hl m _ _ _ _)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (initial z ha).le m

theorem point {τ β c e w Λ Rₘ C K D : ℝ} {v : Device τ β}
    {θ : Traces v} {G : Gaps θ} {x : Zone v.a c 1}
    {S : Space → Space →ₗ[ℝ] Space} (b : Profile G x e w Λ Rₘ C K D S)
    (pw : 0 < w) (z : Space)
    (law : ∀ᵐ y ∂Flight.Species.μ, u y = launch x e (G.state w Λ S) (z,y)) :
    Reading u := by
  have k := b.data.prepared z
  apply prepared k v.sharp
  · rw [scale_eq]
    exact cold_range (Mollifier.range pw _ z)
  · rw [k.profile]
    exact law

end Matched.Resolved.Setup
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
