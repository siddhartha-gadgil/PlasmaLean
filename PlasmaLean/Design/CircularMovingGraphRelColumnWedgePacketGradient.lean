/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketLine

/-! # Uniform passage from the actual smoothed phase cost to cone demand -/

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
variable {a : ℝ} {V : Fin 6 → ℝ → ℝ} {K : Set Space} {f : Cone.Box}
    {θ ξ ρ : ℝ → ℝ} {χ : Cone.Tangent → ℝ} {B N : ℝ}

theorem gradient_row (w : ∀ i, Variation.Weight ε (V i))
    (j : 0 < a) (l : 0 < h) (k : IsCompact K)
    (u : TimeTest T θ ξ) (c : Cone.NormalTest T ρ) (s : Cone.TangentTest χ) (t : ℝ)
    (g : Integrable (Cone.demand r f V (T+2) (a*h) h t))
    (b : ∀ i, Integrable (fun y : Point => gradientSlot r f V B a h (tube θ ρ χ) i (t,y))
      ((volume.restrict K).prod volume)) :
    (∫ x in K, ∑ i, ∫ p, gradientSlot r f V B a h (tube θ ρ χ) i (t,x,p)) ≤
      maxCharge e * θ t * (∫ y, Cone.demand r f V (T+2) (a*h) h t y) := by
  let U := fun (i : Fin 6) (y : Point) => gradientSlot r f V B a h (tube θ ρ χ) i (t,y)
  let F := fun (i : Fin 6) => restrictSlot K (U i)
  have e₁ (i : Fin 6) : Integrable (F i) (volume.prod volume) :=
    (reorder_integral k (b i)).1
  have e₂ (i : Fin 6) : (∫ x in K, ∫ p, U i (x,p)) = ∫ y, ∫ z, F i (y,z) :=
    (integral_prod _ (b i)).symm.trans (reorder_integral k (b i)).2
  change (∫ x in K, ∑ i, ∫ p, U i (x,p)) ≤ _
  rw [integral_finsetSum _ (fun i _ => (b i).integral_prod_left)]
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => e₂ i)]
  rw [← integral_finsetSum _ (fun i _ => (e₁ i).integral_prod_left),← integral_const_mul]
  refine integral_mono_ae (integrable_finsetSum _ fun i _ => (e₁ i).integral_prod_left)
    (g.const_mul _) ?_
  filter_upwards [ae_all_iff.mpr fun i => (e₁ i).prod_right_ae] with y fy
  rw [← integral_finsetSum _ (fun i _ => fy i),← (lineCost_integral r f V θ a h t y).2]
  exact integral_mono (integrable_finsetSum _ fun i _ => fy i)
    (lineCost_integral r f V θ a h t y).1 (lineCost_bound r f K B w j l u c s t y)

theorem aspect (j : a ∈ Ioc (0:ℝ) 1) (q : h ∈ Ioc 0 ε) (y : ε ≤ 1) :
    a*h ∈ Icc (0:ℝ) 1 :=
  ⟨(mul_pos j.1 q.1).le,(mul_le_of_le_one_left q.1.le j.2).trans (q.2.trans y)⟩

def demandRow (r : Realization T e M P D Z L d par angle H l r₀) (f : Cone.Box)
    (V : Fin 6 → ℝ → ℝ) (a h : ℝ) (θ : ℝ → ℝ) (t : ℝ) :=
  maxCharge e * θ t * (∫ y, Cone.demand r f V (T+2) (a*h) h t y)

theorem demandRow_int (w : ∀ i, Variation.Weight ε (V i))
    (j : a ∈ Ioc (0:ℝ) 1) (q : h ∈ Ioc 0 ε) (y : ε ≤ 1)
    (u : TimeTest T θ ξ)
    (g : ∀ᵐ t ∂volume.restrict (Icc 0 T), Cone.ControlAt r f V ε N t) :
    IntegrableOn (demandRow r f V a h θ) (Icc 0 T) :=
  IntegrableOn.continuousOn_mul (continuous_const.mul u.smooth.continuous).continuousOn
    (Cone.control_time r f w (T+2) g q (aspect j q y)).1.integral_prod_left isCompact_Icc

theorem gradient_bound (w : ∀ i, Variation.Weight ε (V i))
    (j : a ∈ Ioc (0:ℝ) 1) (q : h ∈ Ioc 0 ε) (y : ε ≤ 1)
    (k : IsCompact K) (B : ℝ)
    (u : TimeTest T θ ξ) (c : Cone.NormalTest T ρ) (s : Cone.TangentTest χ)
    (g : ∀ᵐ t ∂volume.restrict (Icc 0 T), Cone.ControlAt r f V ε N t) :
    gradient r f K V B a h (tube θ ρ χ) ≤ ∫ t in Icc 0 T, demandRow r f V a h θ t := by
  have i := gradientSlot_integrable r f w (q.1.trans_le q.2) j q y B k
    (tube_smooth u c s).continuous
  have m (n : Fin 6) := iterated_eq (i n)
  unfold gradient
  simp_rw [← m]
  refine row_bound i (demandRow_int w j q y u g) ?_
  filter_upwards [g] with t ht
  exact gradient_row w j.1 q.1 k u c s t (ht (T+2) h q (a*h) (aspect j q y)).1

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
