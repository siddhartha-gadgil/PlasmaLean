/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketSample

/-! # Endpoint extension of the comparison law with angular field error -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Packet
open Remove

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {r : Realization T e M P D Z L d par angle H l r₀}
    {R C ε h : ℝ} {α : Fin 6 → ℝ} {m : Fin 6 → Domain → ℝ}

def chargeCost (r : Realization T e M P D Z L d par angle H l r₀)
    (V : Fin 6 → ℝ → ℝ) (f u : Cone.Box) (A Y ℓ a h t : ℝ) :=
  A*u.mass t + A*(∫ y, Cone.demand r f V Y a h t y) + A*ℓ*f.peak t

def EarlyLaw (r : Realization T e M P D Z L d par angle H l r₀)
    (A Y ε ℓ : ℝ) (V : Fin 6 → ℝ → ℝ) (f u : Cone.Box) : Prop :=
  ∀ ρ χ, Cone.NormalTest T ρ → Cone.TangentTest χ →
  ∀ θ ξ, TimeTest T θ ξ → ∀ δ : ℝ, 0 < δ →
    ∃ h ∈ Ioc 0 ε, ∃ a ∈ Icc (0:ℝ) 1,
      (∫ t in Icc 0 T, ξ t * sample u ρ χ t) ≤
        (∫ t in Icc 0 T, chargeCost r V f u A Y ℓ a h t * θ t) + δ

variable {V : Fin 6 → ℝ → ℝ} {f u : Cone.Box} {A Y ℓ B : ℝ}

theorem cost_int (g : ∀ᵐ t ∂volume.restrict (Icc 0 T), Cone.ControlAt r f V ε B t)
    (b : ∀ i, Variation.Weight ε (V i)) (w : u.Wedge T)
    {a : ℝ} (p : h ∈ Ioc 0 ε) (q : a ∈ Icc (0:ℝ) 1) :
    IntegrableOn (chargeCost r V f u A Y ℓ a h) (Icc 0 T) := by
  have D := (Cone.control_time r f b Y g p q).1.integral_prod_left
  exact (((u.mass_integrable w).const_mul A).add (D.const_mul A)).add
    ((f.peak_integrable T).const_mul (A*ℓ))

theorem cost_nonneg (r : Realization T e M P D Z L d par angle H l r₀)
    (b : ∀ i, Variation.Weight ε (V i)) (f u : Cone.Box)
    (p : 0 ≤ A) (l : 0 ≤ ℓ) (Y a h t : ℝ) :
    0 ≤ chargeCost r V f u A Y ℓ a h t :=
  add_nonneg (add_nonneg (mul_nonneg p (integral_nonneg (u.col_pos t)))
    (mul_nonneg p (integral_nonneg (Cone.demand_nonneg r f b Y a h t))))
    (mul_nonneg (mul_nonneg p l) (f.peak_nonneg t))

theorem smoothed_of_early (g : ∀ᵐ t ∂volume.restrict (Icc 0 T), Cone.ControlAt r f V ε B t)
    (b : ∀ i, Variation.Weight ε (V i)) (w : u.Wedge T) (p : 0 ≤ A) (l : 0 ≤ ℓ)
    (e : EarlyLaw r A Y ε ℓ V f u) : SmoothedLawPlus r A Y ε ℓ V f u := by
  intro ρ χ c k ψ dψ _ pos δ dδ
  obtain ⟨n,hn⟩ := ((trimmed_limit c k w dψ).eventually
    (lt_mem_nhds (sub_lt_self _ (half_pos dδ)))).exists
  obtain ⟨h,ph,a,pa,z⟩ := e ρ χ c k _ _ (primitive_test T dψ pos n) _ (half_pos dδ)
  refine ⟨h,ph,a,pa,?_⟩
  have i : IntegrableOn (chargeCost r V f u A Y ℓ a h) (Icc 0 T) := cost_int g b w ph pa
  have m := IntegrableOn.mul_continuousOn i
    (tail_smooth T dψ).continuous.continuousOn isCompact_Icc
  have j : (∫ t in Icc 0 T, chargeCost r V f u A Y ℓ a h t * primitive T ψ n t) ≤
      ∫ t in Icc 0 T, chargeCost r V f u A Y ℓ a h t * tail T ψ t := by
    refine integral_mono_of_nonneg ?_ m ?_
    · exact ae_of_all _ fun t => mul_nonneg (cost_nonneg r b f u p l _ _ _ _)
        ((primitive_test T dψ pos n).nonneg t)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_le_mul_of_nonneg_left (primitive_le dψ pos n ht)
      (cost_nonneg r b f u p l _ _ _ _)
  change (∫ t in Icc 0 T, ψ t * sample u ρ χ t) ≤
      (∫ t in Icc 0 T, chargeCost r V f u A Y ℓ a h t * tail T ψ t) + δ
  linarith only [hn,z,j]

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
