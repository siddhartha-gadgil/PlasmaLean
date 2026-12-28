/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketReaction

/-! # Field charge of the corrected packet -/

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
variable {θ ξ ρ : ℝ → ℝ} {χ : Cone.Tangent → ℝ} {K : Set Space} {f : Cone.Box}

namespace Family
variable (v : Family r α R)

def fieldPrice (C : ℝ) (i : Fin 6) := |charges e i| * v.priceConstant C i

theorem fieldPrice_nonneg (C : ℝ) (i : Fin 6) : 0 ≤ v.fieldPrice C i :=
  mul_nonneg (abs_nonneg _) (v.price_nonneg C i)

theorem nonneg_action : 0 ≤ v.boundAction := by
  unfold boundAction
  exact add_nonneg (by norm_num) (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun j _ => v.action_nonneg j))

theorem reduced_bound (w : Discrepancy T L C m) (l : L < R) {n : ℕ}
    (p : 0 < h) (q : h ≤ Cone.cutoff n) (a : TimeTest T θ ξ)
    (c : Cone.NormalTest T ρ) (k : Cone.TangentTest χ)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Space) (i : Fin 6) {y : Space} (u : y ≠ 0) :
    reduced (planar r i) (angle i) (m i) 0 (kick e f m i) (tube θ ρ χ)
        (v.test n h i) (t,x,y) ≤
      row T m (v.test n h) (v.test n 0) v.boundAction θ ξ ρ χ i t x y +
        (|charges e i| * θ t * transverse f t x) * fieldFiber m (v.test n h) i t x y := by
  rw [reduced,Pi.zero_apply,zero_mul,add_zero,abs_of_nonneg (tube_nonneg a c k _)]
  refine add_le_add (v.principal_bound w l p q a c k i ht x u) ?_
  have j : 0 ≤ kick e f m i (t,x,y) :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (f.nonneg _ _ _)) (w.bound i (t,x,y) ht).1
  have g := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (spatial_bound c k x).2 (a.nonneg t))
      (norm_nonneg (grad (v.test n h i) (t,x,y)))) j
  refine g.trans_eq ?_
  change |charges e i| * gap f (t,x) * m i (t,x,y) * _ = _
  rw [fieldFiber,transverse]
  ring

theorem mixed_bound (w : Discrepancy T L C m) (l : L < R) {n : ℕ}
    (p : 0 < h) (q : h ≤ Cone.cutoff n)
    (a : TimeTest T θ ξ) (c : Cone.NormalTest T ρ) (k : Cone.TangentTest χ)
    (s : tsupport (spatial ρ χ) ⊆ K) (cp : IsCompact K) (wf : f.Wedge T)
    {B : ℝ} (b : 0 < B) (u : R ≤ B) :
    (∑ i, iterated T K (reduced (planar r i) (angle i) (m i) 0 (kick e f m i)
      (tube θ ρ χ) (v.test n h i))) ≤
      ∫ t in Icc 0 T, timeRow θ ξ ρ χ (boxOf w (v.weight n p.le (q.trans (Cone.cutoff_le n))))
        (corrected w v n) f v.boundAction ((∑ i, v.fieldPrice C i) * Cone.scale n) t := by
  have j (i) := (v.recovered (i := i) n (w.coefficients (K := K) l e f i)
    b u (tube_smooth a c k) (tube_compact a c k) p q cp).1
  have v₁ := v.weight n p.le (q.trans (Cone.cutoff_le n))
  have v₂ := v.weight n le_rfl zero_le_one
  rw [Finset.sum_mul]
  refine price_rows (G := fun i => v.fieldPrice C i * Cone.scale n) w v₁ v₂ v.nonneg_action
    (fun i => mul_nonneg (v.fieldPrice_nonneg C i) (Cone.scale_pos n).le) a c k s wf j ?_
  intro t ht x i hx
  have j₁ := row_int (A := v.boundAction) (θ := θ) (ξ := ξ) (ρ := ρ) (χ := χ) w v₁ v₂ i t x
  obtain ⟨j₂,j₃⟩ := v.field_fiber w l p q i ht x
  have j₄ := j₂.const_mul (|charges e i| * θ t * transverse f t x)
  refine (integral_mono_ae hx (j₁.add j₄) ?_).trans ?_
  · filter_upwards [show ∀ᵐ y : Space, y ≠ 0 by simp [ae_iff]] with y hy
    exact v.reduced_bound w l p q a c k ht x i hy
  · simp only [Pi.add_apply]
    rw [integral_add j₁ j₄,integral_const_mul,massRow]
    refine add_le_add le_rfl ?_
    have j₅ := mul_nonneg (mul_nonneg (abs_nonneg (charges e i)) (a.nonneg t))
      (spatial_pos f t x)
    exact (mul_le_mul_of_nonneg_left j₃ j₅).trans_eq (by unfold fieldPrice; ring)

end Family

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
