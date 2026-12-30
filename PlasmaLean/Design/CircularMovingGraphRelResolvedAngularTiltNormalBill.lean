/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPointBill

/-! # Normal estimate for a corrected light ray -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

open RelJump

open Tail

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    {r : Pulse a h m pm k p D δ R x₀ u₀ u f}
    {A L C U V₀ H S J t : ℝ} {K : Space → ℝ} {d : Space → ℝ}
    {b : Symbol} {c : Profile} {φ : Ray → Weight}

theorem Controlled.normal_estimate (test : Controlled m rate δ L S t K b c φ d)
    (j : Majorant A U V₀ d) (cap : Budget r C H A L S J)
    {B₀ : ℝ} (src : SupportsTail G ρ B₀)
    (ck : ContDiff ℝ 1 K) (hk : HasCompactSupport K) (nk : (∫ x, |K x|) ≤ 1)
    (la : A ≤ L) (ht : t ∈ Icc 0 T) (w : Ray) :
    |(∫ s in (0:ℝ)..t, moment (light K t w c b) s (f s) + moment (φ w) s (f s)) -
      ∫ s in (0:ℝ)..t, moment (light K t w 0 (tangential m b)) s (f s)| ≤
    (bulkCost S C ρ q * U * (∫ s in (0:ℝ)..t, size k p u H s) + |S| * (6 * |C| * U)) +
      tailCost S J B₀ q * V₀ * (∫ s in (0:ℝ)..t, pass A f K t w s) := by
  rw [augmented r test.family test.symbol test.profile ck ht w,
    add_right_comm _ (|S| * (6 * |C| * U)),← intervalIntegral.integral_const_mul]
  refine (abs_sub ..).trans (add_le_add ?_ (test.start_cost j cap ck hk nk la ht w))
  refine split_time ht.1 (IntervalIntegrable.const_mul (size_cont k p u H |>.intervalIntegrable _ _) _)
    (along (pass_cont r ck.continuous hk A t) ht w) ?_
  intro s hs
  have ds : |t-s| ≤ S := by
    rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
    exact (sub_le_self t hs.1).trans (ht.2.trans cap.caps.time)
  exact test.point j cap src ck hk nk (Icc_subset_Icc_right ht.2 hs) ds w


end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
