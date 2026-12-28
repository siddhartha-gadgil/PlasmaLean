/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketMixed

/-! # The ordinary, singular and dyadic packets in the cone comparison -/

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

def corrected (w : Discrepancy T L C m) (v : Family r α R) (n : ℕ) : Cone.Box :=
  boxOf w (v.weight n le_rfl zero_le_one)

theorem corrected_wedge (w : Discrepancy T L C m) (v : Family r α R) (n : ℕ) :
    (corrected w v n).Wedge T := wedge _ _

theorem comparison (w : Discrepancy T L C m) (v : Family r α R) (n : ℕ)
    (s z : ℝ) (x : Cone.Tangent) :
    (activeSingular w α).val s z x ≤ 3*(corrected w v n).val s z x +
      (24*π*C)*Cone.cutoff n :=
  singular_le w (Cone.cutoff_pos n) (v.weight n le_rfl zero_le_one) (v.price n le_rfl zero_le_one)
    (s,stack x z)

theorem spherical {f : Cone.Box} {A B Y N : ℝ}
    (w : Discrepancy T L C m) (v : Family r α R)
    (wf : f.Wedge T) (b : 0 ≤ B) (tr : Multiplier.Translations r α B)
    (p : 0 ≤ A)
    (plain : Cone.SmoothedLaw r A Y 1 (fun _ _ => 1) f (ordinary w))
    (mixed : ∀ n, Cone.SmoothedLaw r A Y (Cone.cutoff n)
      (Multiplier.collisionWeights α n) f (corrected w v n))
    (field : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ z : ℝ, ∀ᵐ x,
      f.val t z x ≤ N * Cone.retarded (Cone.packet (ordinary w) f (activeSingular w α) t) t z x) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ z : ℝ, ∀ᵐ x,
      f.val t z x = 0 ∧ (ordinary w).val t z x = 0 ∧ (activeSingular w α).val t z x = 0 ∧
        ∀ n, (corrected w v n).val t z x = 0 := by
  let J := ∫ x, Cone.beta x
  let L₀ := max 3 (max (24*π*C) (max J (max (J*budget L C) N)))
  have l₁ : 3 ≤ L₀ := le_max_left _ _
  have l₂ : max (24*π*C) (max J (max (J*budget L C) N)) ≤ L₀ := le_max_right _ _
  have l₃ := (le_max_right _ _).trans l₂
  have l₄ := (le_max_right _ _).trans l₃
  refine Cone.spherical_smoothed r f (ordinary w) (activeSingular w α)
    (corrected w v) (L₀ := L₀) (by linarith only [l₁])
    ((le_max_left _ _).trans l₃) ((le_max_left _ _).trans l₄)
    wf (wedge _ _) (wedge _ _) (corrected_wedge w v) b tr p plain mixed ?_ ?_
  · exact fun n => ae_of_all _ fun t => ae_of_all _ fun z => ae_of_all _ fun x =>
      singular_box w l₁ ((le_max_left _ _).trans l₂) (Cone.cutoff_pos n)
        (v.weight n le_rfl zero_le_one) (v.price n le_rfl zero_le_one) t z x
  · filter_upwards [field] with t h
    filter_upwards [h] with z j
    filter_upwards [j] with x y
    exact y.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans l₄)
      (integral_nonneg fun _ => Cone.Box.nonneg _ _ _ _))

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
