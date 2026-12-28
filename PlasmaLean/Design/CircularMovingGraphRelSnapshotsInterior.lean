/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSnapshotsSandwich

/-! # Recovering instantaneous estimates on the closed pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening
open Conduction.Transit


/-- There is a strictly interior interval near every pulse time, including
either endpoint. -/
theorem near_interval {t ρ : ℝ} (ht : t ∈ Icc (0:ℝ) 10) (p : 0 < ρ) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 10 ∧ ∀ s ∈ Ioc a b, dist s t < ρ := by
  have q : max 0 (t-ρ) < min 10 (t+ρ) :=
    max_lt (lt_min (by norm_num) (by linarith [ht.1]))
      (lt_min (by linarith [ht.2]) (by linarith))
  obtain ⟨a,l,u⟩ := exists_between q
  obtain ⟨b,r,m⟩ := exists_between u
  refine ⟨a,b,(max_lt_iff.mp l).1,r,(lt_min_iff.mp m).1,?_⟩
  intro s hs
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [(max_lt_iff.mp l).2,(lt_min_iff.mp m).2,hs.1,hs.2]

theorem instant_of_intervals {f g : ℕ → ℝ → ℝ} {C B δ : ℝ} (c : 0 ≤ C) (p : 0 < δ)
    (compare : ∀ n, ∀ t ∈ Icc (0:ℝ) 10, ∀ s ∈ Icc (0:ℝ) 10,
      f n t ≤ g n s + C * |t-s|)
    (integrable : ∀ n, ∀ a b : ℝ, 0 < a → a < b → b < 10 → IntegrableOn (g n) (Ioc a b))
    (bound : ∀ a b : ℝ, 0 < a → a < b → b < 10 →
      ∃ K, K ≤ (b-a)*B ∧ Tendsto (fun n => ∫ t in Ioc a b, g n t) atTop (𝓝 K)) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) 10, f n t ≤ B+δ := by
  let ρ := δ/2/(C+1)
  have pos : 0 < ρ := by unfold ρ; positivity
  have small : C*ρ ≤ δ/2 := by
    have h : (C+1)*ρ = δ/2 := mul_div_cancel₀ _ (by positivity)
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) pos.le).trans_eq h
  obtain ⟨Z,inside,fin,cover⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=10)).finite_cover_balls
    (half_pos pos)
  have statement : ∀ᶠ n in atTop, ∀ u ∈ Z, ∀ t ∈ Icc (0:ℝ) 10, dist t u < ρ/2 →
      f n t ≤ B+δ := by
    refine (eventually_all_finite fin).mpr ?_
    intro u hu
    obtain ⟨a,b,pa,l,pb,near⟩ := near_interval (inside hu) (half_pos pos)
    obtain ⟨K,bk,h⟩ := bound a b pa l pb
    have hi := bk.trans_lt (mul_lt_mul_of_pos_left (lt_add_of_pos_right B (half_pos p))
      (sub_pos.mpr l))
    filter_upwards [h.eventually_le_const hi] with n hn t ht d
    have e : (∫ _ in Ioc a b, f n t-δ/2) ≤ ∫ s in Ioc a b, g n s := by
      refine integral_mono_ae (integrable_const _) (integrable n a b pa l pb) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have close : |t-s| ≤ ρ := by
        rw [← Real.dist_eq]
        exact (dist_triangle_right _ _ u).trans (by linarith [near _ hs])
      have w := compare n t ht s ⟨pa.le.trans hs.1.le,hs.2.trans pb.le⟩
      linarith [(mul_le_mul_of_nonneg_left close c).trans small]
    rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr l.le),
      smul_eq_mul] at e
    linarith only [le_of_mul_le_mul_left (e.trans hn) (sub_pos.mpr l)]
  filter_upwards [statement] with n hn t ht
  obtain ⟨u,hu,k⟩ := mem_iUnion₂.mp (cover ht)
  exact hn u hu t ht (mem_ball.mp k)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
