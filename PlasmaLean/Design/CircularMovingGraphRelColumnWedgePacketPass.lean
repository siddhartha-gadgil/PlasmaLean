/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketCost

/-! # Removing the puncture with variable smoothing scales -/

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
variable {θ ξ ρ : ℝ → ℝ} {χ : Cone.Tangent → ℝ} {u f : Cone.Box}
    {K : Set Space} {A B J A₀ G W N ℓ δ I : ℝ} {V : Fin 6 → ℝ → ℝ}
    {ν : Fin 6 → Domain → ℝ} {φ : ℝ → Pulse.Weight}

/-- The inner radius is chosen before the scales. No uniform estimate in
the inner radius on the scales themselves is assumed. -/
theorem pass (w : Discrepancy T L C m) (o : Weight ν)
    (b : ∀ i, Variation.Weight ε (V i)) (p : 0 < ε) (y : ε ≤ 1)
    (rate : ∀ i z, V i ‖z.2.2‖ ≤ 2 * ν i z)
    (g : ∀ᵐ t ∂volume.restrict (Icc 0 T), Cone.ControlAt r f V ε N t)
    (q : 0 ≤ J) (n : 0 ≤ A) (d : Budget T e A J A₀ G W) (l : 0 ≤ ℓ)
    (a : TimeTest T θ ξ) (c : Cone.NormalTest T ρ) (s : Cone.TangentTest χ)
    (k : IsCompact K) (wf : f.Wedge T) (wu : u.Wedge T)
    (ann : ∀ᶠ j in 𝓝[>] 0, Estimate r f K m V B A J (tube θ ρ χ) (φ j))
    (t : Tendsto (fun j => adjoint r f K m (φ j)) (𝓝[>] 0) (𝓝 I))
    (r₀ : I ≤ ∫ t in Icc 0 T, timeRow θ ξ ρ χ u (boxOf w o) f A₀ (G*ℓ) t)
    (dδ : 0 < δ) :
    ∃ h ∈ Ioc 0 ε, ∃ a ∈ Icc (0:ℝ) 1,
      (∫ t in Icc 0 T, ξ t * sample u ρ χ t) ≤
        (∫ t in Icc 0 T, chargeCost r V f (boxOf w o) W (T+2) ℓ a h t * θ t) + δ := by
  obtain ⟨j,hj,mj⟩ :=
    (ann.and (t.eventually (gt_mem_nhds (lt_add_of_pos_right I (half_pos dδ))))).exists
  obtain ⟨x,hx,z,hz,h⟩ := hj _ (half_pos dδ) ε p
  refine ⟨z,hz,x*z,aspect hx hz y,?_⟩
  have r₁ := reaction_bound w o b p rate k a c s
  have r₂ := gradient_bound b hx hz y k B a c s g
  have r₃ := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left r₁ n) r₂) q
  have r₄ := integral_cost b g hx hz y d l a c s wu (wedge w o) wf
  linarith only [mj,h,r₀,r₃,r₄]

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
