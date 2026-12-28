/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketPass

/-! # Ordinary and mixed early time laws -/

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
variable {f : Cone.Box} {A B W N : ℝ}

theorem base_early (w : Discrepancy T L C m) (l : L < R)
    (o : 0 < B) (j : R ≤ B) (wf : f.Wedge T)
    (g : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      Cone.ControlAt r f (fun _ _ => 1) 1 N t)
    (n : 0 ≤ A) (d : Budget T e A 1 2 0 W)
    (input : BaseInput r f m B A) :
    EarlyLaw r W (T+2) 1 1 (fun _ _ => 1) f (ordinary w) := by
  intro ρ χ c k θ ξ a δ dδ
  obtain ⟨K,cp,s,ann⟩ := input ρ χ c k θ ξ a
  have x := tube_smooth a c k
  have y := tube_compact a c k
  have z := tube_nonneg a c k
  have h := tendsto_finsetSum Finset.univ fun i _ =>
    ((w.coefficients (K := K) l e f i).plain_limit r i o j x y cp).2
  have u := plain_bound w l a c k r s cp wf o j
  refine pass (B := B) (φ := fun b => baseTests B b (tube θ ρ χ)) w one_weight
    (fun _ => Variation.one_weight 1) zero_lt_one le_rfl (by intros; norm_num [one])
    g zero_le_one n d zero_le_one a c k cp wf (wedge w one_weight) ?_ h ?_ dδ
  · filter_upwards [ann,self_mem_nhdsWithin] with b hb pb
    exact hb (base_annular o pb x y z)
  · rw [zero_mul]
    exact u

theorem Family.mixed_early (v : Family r α R) (w : Discrepancy T L C m)
    (l : L < R) (o : 0 < B) (j : R ≤ B) (wf : f.Wedge T)
    (n : ℕ) (g : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      Cone.ControlAt r f (Multiplier.collisionWeights α n) (Cone.cutoff n) N t)
    (p : 0 ≤ A) (d : Budget T e A (5/4) v.boundAction (∑ i, v.fieldPrice C i) W)
    (input : MixedInput v f m B A) :
    EarlyLaw r W (T+2) (Cone.cutoff n) (Cone.scale n)
      (Multiplier.collisionWeights α n) f (corrected w v n) := by
  intro ρ χ c k θ ξ a δ dδ
  have u := cutoff_limit.eventually (input n ρ χ c k θ ξ a)
  have u₁ := (tendsto_nhdsWithin_iff.mp cutoff_limit).1.eventually
    (gt_mem_nhds (Cone.cutoff_pos n))
  have u₂ := (v.recovery w n c k a).eventually (lt_mem_nhds (sub_lt_self _ (half_pos dδ)))
  obtain ⟨t,ht,ht₁,ht₂⟩ := (u.and (u₁.and u₂)).exists
  have b := Cone.cutoff_pos t
  have q : Cone.cutoff t ≤ Cone.cutoff n := ht₁.le
  obtain ⟨K,cp,s,ann⟩ := ht q
  have x := tube_smooth a c k
  have y := tube_compact a c k
  have z := tube_nonneg a c k
  have h := tendsto_finsetSum Finset.univ fun i _ =>
    (v.recovered (i := i) n (w.coefficients (K := K) l e f i) o j x y b q cp).2
  have y₁ := v.mixed_bound w l b q a c k s cp wf o j
  have m₁ : ∀ᶠ i in 𝓝[>] 0, Estimate r f K m (Multiplier.collisionWeights α n)
      B A (5/4) (tube θ ρ χ) (v.tests n B (Cone.cutoff t) i (tube θ ρ χ)) := by
    filter_upwards [ann,self_mem_nhdsWithin] with i hi pi
    exact hi (v.annular n b q o pi x y z)
  obtain ⟨h₁,p₁,a₁,p₂,w₁⟩ := pass
    (φ := fun i => v.tests n B (Cone.cutoff t) i (tube θ ρ χ))
    w (v.weight n le_rfl zero_le_one) (Variation.active_weight α n)
    (Cone.cutoff_pos n) (Cone.cutoff_le n) (v.rate_le n)
    g (by norm_num : (0:ℝ) ≤ 5/4) p d (Cone.scale_pos n).le a c k cp wf
    (wedge w (v.weight n b.le (Cone.cutoff_le t))) m₁ h y₁ (half_pos dδ)
  refine ⟨h₁,p₁,a₁,p₂,?_⟩
  exact (sub_le_iff_le_add.mp (ht₂.le.trans w₁)).trans_eq (by
    rw [add_assoc,add_halves]
    rfl)

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
