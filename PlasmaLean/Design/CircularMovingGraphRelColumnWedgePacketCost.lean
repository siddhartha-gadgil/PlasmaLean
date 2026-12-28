/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketApprox

/-! # The time budget of both packet laws -/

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
variable {θ ξ ρ : ℝ → ℝ} {χ : Cone.Tangent → ℝ} {u U f : Cone.Box}
    {a J A A₀ G ℓ W N : ℝ} {V : Fin 6 → ℝ → ℝ}

/-- The same large coefficient is used in the plain and mixed packets. -/
structure Budget (T e A J A₀ G W : ℝ) : Prop where
  mass : A₀ + J * (A * 2) ≤ W
  demand : J * maxCharge e ≤ W
  field : G * (2*T) ≤ W
  nonneg : 0 ≤ G

theorem row_cost (r : Realization T e M P D Z L d par angle H l r₀)
    (a h : ℝ) (b : ∀ i, Variation.Weight ε (V i)) (d : Budget T e A J A₀ G W)
    (l : 0 ≤ ℓ) (c : TimeTest T θ ξ) (ρ : ℝ → ℝ) (χ : Cone.Tangent → ℝ)
    (u U : Cone.Box) (t : ℝ) (j : f.mass t ≤ 2*T*f.peak t) :
    timeRow θ ξ ρ χ u U f A₀ (G*ℓ) t +
      J * (A * reactionRow U θ t + demandRow r f V a h θ t) ≤
        chargeCost r V f U W (T+2) ℓ (a*h) h t * θ t - ξ t * sample u ρ χ t := by
  have v := c.nonneg t
  have z : 0 ≤ U.mass t := integral_nonneg (U.col_pos t)
  have p : 0 ≤ ∫ y, Cone.demand r f V (T+2) (a*h) h t y :=
    integral_nonneg (Cone.demand_nonneg r f b (T+2) (a*h) h t)
  have m := mul_le_mul_of_nonneg_right d.mass (mul_nonneg v z)
  have n := mul_le_mul_of_nonneg_right d.demand (mul_nonneg v p)
  have g := mul_le_mul_of_nonneg_left j (mul_nonneg (mul_nonneg d.nonneg l) v)
  have y := mul_le_mul_of_nonneg_right d.field (mul_nonneg (mul_nonneg l v) (f.peak_nonneg t))
  unfold timeRow reactionRow demandRow chargeCost
  linarith only [m,n,g,y]

theorem integral_cost (b : ∀ i, Variation.Weight ε (V i))
    (g : ∀ᵐ t ∂volume.restrict (Icc 0 T), Cone.ControlAt r f V ε N t)
    (j : a ∈ Ioc (0:ℝ) 1) (q : h ∈ Ioc 0 ε) (y : ε ≤ 1)
    (d : Budget T e A J A₀ G W) (l : 0 ≤ ℓ) (c : TimeTest T θ ξ)
    (o : Cone.NormalTest T ρ) (k : Cone.TangentTest χ)
    (w : u.Wedge T) (v : U.Wedge T) (wf : f.Wedge T) :
    (∫ t in Icc 0 T, timeRow θ ξ ρ χ u U f A₀ (G*ℓ) t) +
      J * (A * (∫ t in Icc 0 T, reactionRow U θ t) +
        (∫ t in Icc 0 T, demandRow r f V a h θ t)) ≤
      (∫ t in Icc 0 T, chargeCost r V f U W (T+2) ℓ (a*h) h t * θ t) -
        ∫ t in Icc 0 T, ξ t * sample u ρ χ t := by
  have i := time_price c o k w v wf A₀ (G*ℓ)
  have h₁ := (reactionRow_int v c).const_mul A
  have h₂ := demandRow_int b j q y c g
  have h₃ : IntegrableOn (fun t => A * reactionRow U θ t + demandRow r f V a h θ t)
      (Icc 0 T) := h₁.add h₂
  have h₄ : IntegrableOn (fun t => chargeCost r V f U W (T+2) ℓ (a*h) h t * θ t)
      (Icc 0 T) :=
    IntegrableOn.mul_continuousOn (cost_int g b v q (aspect j q y))
      c.smooth.continuous.continuousOn isCompact_Icc
  have h₅ : IntegrableOn (fun t => ξ t * sample u ρ χ t) (Icc 0 T) :=
    IntegrableOn.continuousOn_mul c.cont.continuousOn (sample_int o k w) isCompact_Icc
  rw [← integral_const_mul A,← integral_add h₁ h₂,← integral_const_mul J,
    ← integral_add i (h₃.const_mul J),← integral_sub h₄ h₅]
  exact integral_mono_ae (i.add (h₃.const_mul J)) (h₄.sub h₅)
    ((wedge_mass wf r.pt.le).mono fun t h' => row_cost r a h b d l c ρ χ u U t h')

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
