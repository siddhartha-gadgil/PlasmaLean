/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketEarlyLaws

/-! # The two comparison laws from the annular inputs -/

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
variable {f : Cone.Box} {A B S N : ℝ}

theorem Family.budgets (v : Family r α R) (C A : ℝ) :
    ∃ W : ℝ, 0 ≤ W ∧ Budget T e A 1 2 0 W ∧
      Budget T e A (5/4) v.boundAction (∑ i, v.fieldPrice C i) W := by
  let b := max (2+1*(A*2)) (1*maxCharge e)
  let c := max (v.boundAction+5/4*(A*2)) (5/4*maxCharge e)
  let d := (∑ i, v.fieldPrice C i) * (2*T)
  let W := max (max 0 b) (max c d)
  have p : max 0 b ≤ W := le_max_left _ _
  have q : max c d ≤ W := le_max_right _ _
  have h : 0 ≤ W := (le_max_left _ _).trans p
  have u : b ≤ W := (le_max_right _ _).trans p
  have z : c ≤ W := (le_max_left _ _).trans q
  exact ⟨W,h,⟨(le_max_left _ _).trans u,(le_max_right _ _).trans u,
    by rwa [zero_mul],le_rfl⟩,⟨(le_max_left _ _).trans z,(le_max_right _ _).trans z,
      (le_max_right _ _).trans q,Finset.sum_nonneg fun i _ => v.fieldPrice_nonneg C i⟩⟩

/-- The coefficient, radius and logarithmic convention are common to both
laws. The annuli and the two smoothing scales need not be common. -/
theorem laws_of_inputs (w : Discrepancy T L C m) (v : Family r α R)
    (l : L < R) (o : 0 < B) (j : R ≤ B) (wf : f.Wedge T)
    (b : 0 ≤ S) (tr : Multiplier.Translations r α S)
    (p : 0 ≤ A) (plain : BaseInput r f m B A) (mixed : MixedInput v f m B A) :
    ∃ W : ℝ, 0 ≤ W ∧
      SmoothedLawPlus r W (T+2) 1 1 (fun _ _ => 1) f (ordinary w) ∧
      ∀ n, SmoothedLawPlus r W (T+2) (Cone.cutoff n) (Cone.scale n)
        (Multiplier.collisionWeights α n) f (corrected w v n) := by
  obtain ⟨W,q,d₀,d₁⟩ := v.budgets C A
  obtain ⟨F,_,z⟩ := Cone.control_of_translations r f b tr
  have g₀ := z.mono fun _ h => h.1
  have g₁ (n : ℕ) := z.mono fun _ h => h.2 n
  refine ⟨W,q,?_,?_⟩
  · exact smoothed_of_early g₀ (fun _ => Variation.one_weight 1) (wedge _ _) q zero_le_one
      (base_early w l o j wf g₀ p d₀ plain)
  · intro n
    exact smoothed_of_early (g₁ n) (Variation.active_weight α n) (corrected_wedge w v n)
      q (Cone.scale_pos n).le (v.mixed_early w l o j wf n (g₁ n) p d₁ mixed)

/-- The packet comparison closes for one physical wedge with a bounded
discrepancy, the two annular estimates and the retarded field inequality. -/
theorem spherical_of_inputs (w : Discrepancy T L C m) (v : Family r α R)
    (l : L < R) (o : 0 < B) (j : R ≤ B) (wf : f.Wedge T)
    (b : 0 ≤ S) (tr : Multiplier.Translations r α S)
    (p : 0 ≤ A) (plain : BaseInput r f m B A) (mixed : MixedInput v f m B A)
    (field : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ z : ℝ, ∀ᵐ x,
      f.val t z x ≤ N * Cone.retarded (Cone.packet (ordinary w) f (activeSingular w α) t) t z x) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ z : ℝ, ∀ᵐ x,
      f.val t z x = 0 ∧ (ordinary w).val t z x = 0 ∧ (activeSingular w α).val t z x = 0 ∧
        ∀ n, (corrected w v n).val t z x = 0 := by
  obtain ⟨W,q,u,y⟩ := laws_of_inputs w v l o j wf b tr p plain mixed
  exact spherical_plus w v wf b tr q u y field

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
