/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketMass

/-! # Application of the absolute-value transport estimate to the physical packets -/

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

theorem Discrepancy.coefficients (w : Discrepancy T L C m) (a : L < R)
    (e : ℝ) (f : Cone.Box) (i : Fin 6) :
    Coefficients T K R (m i) 0 (kick e f m i) := by
  have b : ∀ᵐ z ∂region T K, |m i z| ≤ C := by
    filter_upwards [region_time T K] with z u
    rw [abs_of_nonneg (w.bound i z u).1]
    exact (w.bound i z u).2
  refine ⟨(w.meas i).aestronglyMeasurable,⟨C,b⟩,w.inside i a,integrable_zero _ _ _,
    ((measurable_const.mul ((gap_meas f).comp
      Remove.location.continuous.measurable)).mul (w.meas i)).aestronglyMeasurable,
    ⟨|charges e i| * f.bound * C,?_⟩,?_⟩
  · filter_upwards [b] with z y
    have q : 0 ≤ gap f (Remove.location z) := f.nonneg _ _ _
    rw [kick,abs_mul,abs_of_nonneg (mul_nonneg (abs_nonneg _) q)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (f.le _ _ _) (abs_nonneg _)) y
      (abs_nonneg _) (mul_nonneg (abs_nonneg _) f.pos)
  filter_upwards [w.inside (K := K) i a] with z y h
  have v : m i z = 0 := by_contra fun k => (y k).2.not_ge h
  simp [kick,v]

theorem plain_term (w : Discrepancy T L C m) (a : TimeTest T θ ξ)
    (c : Cone.NormalTest T ρ) (k : Cone.TangentTest χ)
    {t : ℝ} (b : t ∈ Ioc 0 T) (x : Space) (i : Fin 6)
    (y : Space) :
    plain (planar r i) (m i) 0 (tube θ ρ χ) (t,x,y) ≤
      row T m one one 2 θ ξ ρ χ i t x y := by
  by_cases j : m i (t,x,y) = 0
  · simp [plain,row,weighted,phase,b.1,b.2,j]
  have u := tube_stream a c k (Ioc_subset_Icc_self b) (x := x)
    (w.support i (t,x,y) b j).1 (Average.V_bound (masses_pos i) y)
  have v := mul_le_mul_of_nonneg_left u (w.bound i (t,x,y) b).1
  simp only [plain,Pi.zero_apply,zero_mul,add_zero,row,weighted,phase_eq m i (t,x,y) b,one]
  exact v.trans_eq (by ring)

theorem plain_bound (w : Discrepancy T L C m) (o : L < R)
    (a : TimeTest T θ ξ) (c : Cone.NormalTest T ρ) (k : Cone.TangentTest χ)
    (r : Realization T e M P D Z L d par angle H l r₀)
    (s : tsupport (spatial ρ χ) ⊆ K) (cp : IsCompact K) (wf : f.Wedge T)
    {B : ℝ} (b : 0 < B) (u : R ≤ B) :
    (∑ i, iterated T K (plain (planar r i) (m i) 0 (tube θ ρ χ))) ≤
      (∫ t in Icc 0 T, timeRow θ ξ ρ χ (ordinary w) (ordinary w) f 2 0 t) := by
  have j (i) := ((w.coefficients (K := K) o e f i).plain_limit r i b u
    (tube_smooth a c k) (tube_compact a c k) cp).1
  have v := price_rows (G := fun _ => 0) w one_weight one_weight
    (by norm_num : (0:ℝ) ≤ 2) (fun _ => le_rfl) a c k s wf j
  simp only [Finset.sum_const_zero] at v
  refine v fun t ht x i hx => ?_
  rw [massRow,zero_mul,zero_mul,add_zero]
  exact integral_mono hx (row_int w one_weight one_weight i t x) (plain_term w a c k ht x i)

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
