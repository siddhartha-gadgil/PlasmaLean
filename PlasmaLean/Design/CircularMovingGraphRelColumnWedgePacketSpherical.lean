/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketLaw

/-! # Spherical closure for the full corrected field error -/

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

theorem spherical_plus {f : Cone.Box} {A B Y N : ℝ}
    (w : Discrepancy T L C m) (v : Family r α R)
    (wf : f.Wedge T) (b : 0 ≤ B) (tr : Multiplier.Translations r α B)
    (p : 0 ≤ A)
    (plain : SmoothedLawPlus r A Y 1 1 (fun _ _ => 1) f (ordinary w))
    (mixed : ∀ n, SmoothedLawPlus r A Y (Cone.cutoff n) (Cone.scale n)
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
  obtain ⟨W,_,j⟩ := Cone.control_of_translations r f b tr
  let J₀ := max A (A*(Cone.envelopeFactor Y*W)+A)
  have c : A ≤ J₀ := le_max_left _ _
  have g : A*(Cone.envelopeFactor Y*W)+A ≤ J₀ := le_max_right _ _
  refine Cone.spherical_local f (ordinary w) (activeSingular w α)
    (corrected w v) r.pt.le (L := L₀) (by linarith only [l₁])
    ((le_max_left _ _).trans l₃) ((le_max_left _ _).trans l₄)
    wf (wedge _ _) (wedge _ _) (corrected_wedge w v) (p.trans c) ?_ ?_ ?_ ?_
  · exact local_plus plain (fun _ => Variation.one_weight 1)
      (j.mono fun _ h => h.1) (wedge _ _) p zero_le_one c (by simpa using g)
  · intro n
    refine local_plus (mixed n) (Variation.active_weight α n)
      (j.mono fun _ h => h.2 n) (corrected_wedge w v n) p (Cone.scale_pos n).le c ?_
    rw [← mul_assoc,← mul_assoc,← add_mul,mul_assoc A (Cone.envelopeFactor Y) W]
    exact mul_le_mul_of_nonneg_right g (Cone.scale_pos n).le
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
