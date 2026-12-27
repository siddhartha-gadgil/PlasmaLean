/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKatoPole

/-! # Removing the fixed-width errors in the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

open Translate
variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {α η N : ℝ}
    {χ W : ℝ → Y → ℝ} {K : Set Y}

theorem uncut (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (i : Fin 6) (law : ∀ s, 0 < s → angle i s = α/s^3) (pα : 0 ≤ α)
    (c : Probe T K χ) (w : ContDiff ℝ 1 (Function.uncurry W)) (v : ∀ t, SpinFree (W t)) :
    (∫ t in Ioc 0 T, ∫ x, lhsRaw χ W (speciesPhase r i) (speciesFlow r i) t x) ≤
      (∫ x, χ 0 x * |seedProfile l r₀ Z i x-W 0 x|) +
      ∫ t in Ioc 0 T, ∫ x, rhsRaw χ W (slice (Q i)) (speciesFlow r i) t x := by
  apply le_of_tendsto (left_limit c w (confined_phase r i) (confined_flow r i))
  filter_upwards [eventually_mem_nhdsWithin] with h hp
  have p : 0 < h := hp
  have k := c.compact
  obtain ⟨N,m⟩ := k.exists_bound_of_continuousOn continuous_snd.continuousOn
  have b (x) (hx : x ∈ K ∩ {x | h ≤ ‖x.2‖}) : ‖x.2‖ ∈ Icc (2*(h/2)) N :=
    ⟨by rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]; exact hx.2,m x hx.1⟩
  have pc := punctured c p
  apply (raw r src i law pα pc (half_pos p) b w v).trans
  have t (t) (ht : t ∈ Icc 0 T) (x) : puncture h χ t x ≤ χ t x :=
    mul_le_of_le_one_right (c.sign t ht x) (sub_le_self _ (Radial.range_scaled _ _).1)
  apply add_le_add
  · have a := ((seedProfile_local l r₀ Z i).integrableOn_isCompact k).sub
      ((slice_space w 0).continuous.continuousOn.integrableOn_compact k)
    have int (F : ℝ → Y → ℝ) (q : ContDiff ℝ 1 (Function.uncurry F))
        (off : ∀ x ∉ K, F 0 x = 0) :
        Integrable (fun x => F 0 x * |seedProfile l r₀ Z i x - W 0 x|) := by
      rw [← integrableOn_iff_integrable_of_support_subset (s:=K) (by
        intro x hx; exact by_contra fun l => hx (by simp [off x l]))]
      have y := (slice_space q 0).continuous
      obtain ⟨C,bc⟩ := k.exists_bound_of_continuousOn y.continuousOn
      exact a.abs.bdd_mul y.aestronglyMeasurable ((ae_restrict_mem k.measurableSet).mono bc)
    exact integral_mono (int _ pc.smooth (fun x l => pc.off _ x (fun g => l g.1)))
      (int _ c.smooth (c.off 0)) (fun x => mul_le_mul_of_nonneg_right (t 0 ⟨le_rfl,r.pt.le⟩ x)
        (abs_nonneg _))
  have q := confined_source r src i
  have m := confined_flow r i
  rw [← box_off k (rhs_conf m q c w) (fun t x l => by simp [rhsRaw,c.off _ x l]),
    ← box_off k (rhs_conf m q pc w) (fun t x l => by simp [rhsRaw,puncture,c.off _ x l])]
  apply integral_mono_ae (box_int k (rhs_conf m q pc w)) (box_int k (rhs_conf m q c w))
  filter_upwards [box_mem T k] with y hy
  exact mul_le_mul_of_nonneg_right (t _ hy.1 _) (abs_nonneg _)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
