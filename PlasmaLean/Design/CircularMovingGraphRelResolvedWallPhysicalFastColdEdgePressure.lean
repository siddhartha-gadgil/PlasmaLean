/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdEdgeSplit

/-! # Retaining the transition pressure where the dipole is largest -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual
open Forms
namespace Cap
variable {O : Set Space} {d n₀ : ℝ} {z₀ y₀ p n : Space} {h q₀ B t ξ : ℝ} {b : Surface O} {f : Space → ℝ} {V : Space → Space}

namespace EdgePrice

/-- A bookkeeping factor for the price. The actual cooling law remains
Matched.cold throughout. -/
def tariff (θ : ℝ) := (if θ ≤ 0.01 then 354/360 else (1:ℝ)) * cold θ

theorem tariff_le {θ : ℝ} (h : θ ∈ Icc (0:ℝ) 1) : tariff θ ≤ cold θ := by
  apply mul_le_of_le_one_left (cold_range h).1.le
  split <;> norm_num

theorem rate_scale : Scale tariff 61.2 := by
  refine ⟨by norm_num,?_,?_⟩
  · intro θ h
    refine ⟨mul_pos ?_ (cold_range h).1,(tariff_le h).trans (cold_range h).2⟩
    split <;> norm_num
  intro θ h
  obtain ⟨A,p,w,j⟩ := scale_cold.price h
  exact ⟨A,p,w,(mul_le_mul_of_nonneg_right (tariff_le (Ioc_subset_Icc_self h))
    (by positivity)).trans j⟩

/-- If the exterior plasma occupies at most one percent of the
mollifier window, at least 99 percent of the transition factor remains. -/
theorem extra (J : Gaps u) (d : 0 < r) (z : Space)
    (l : fraction r (outsideRegion v) z ≤ 0.01) (e : 0 ≤ B)
    (j : B ≤ scalar r J.G z) :
    (28.8 + 0.495*B) * fraction r (outsideRegion v) z ≤ J.pressure r z := by
  have w := (pressure_side J d z).2
  have n := (Mollifier.range d (outsideRegion v) z).1
  have m := mul_le_mul_of_nonneg_left (mul_le_mul (show 0.99 ≤
    1 - fraction r (outsideRegion v) z from by linarith only [l]) j e
      (by linarith only [l])) n
  unfold transition at w
  linarith only [w,m]

theorem lowered {G X Y θ : ℝ} (p : 0 < t) (q : 0 ≤ G) (d : 0 ≤ θ)
    (m : t * X ≤ K * θ) (s : 0 ≤ B) (h : K * B ≤ t * G * Y)
    (u : Y * θ ≤ P) : X * B ≤ G * P := by
  apply (mul_le_mul_iff_right₀ p).mp
  linarith only [mul_le_mul_of_nonneg_right m s,mul_le_mul_of_nonneg_right h d,
    mul_le_mul_of_nonneg_left u (mul_nonneg p.le q)]

end EdgePrice

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
