/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCapKnots

/-! # A certified uniform constant for mild cooling throughout the cap -/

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

theorem power_price {Y : ℝ} (p : 0 ≤ Y) (l : 1.5 ≤ h) (e : price h ≤ Y) :
    (1.018*h+1.67)*27000 ≤ 2.96*Y^3 := by
  obtain ⟨a,b,c,d,m,n,z⟩ := knots
  rcases le_total h 2 with k|k
  · linarith only [l,k,e,segment (by norm_num) l k a b,tangent 31.18 (by norm_num) p]
  have l := k
  rcases le_total h 3 with k|k
  · linarith only [l,k,e,segment (by norm_num) l k b c,tangent 34.46 (by norm_num) p]
  have l := k
  rcases le_total h 5 with k|k
  · linarith only [l,k,e,segment (by norm_num) l k c d,tangent 39.32 (by norm_num) p]
  have l := k
  rcases le_total h 6 with k|k
  · linarith only [l,k,e,segment (by norm_num) l k d m,tangent 41.69 (by norm_num) p]
  have l := k
  rcases le_total h 9 with k|k
  · linarith only [l,k,e,segment (by norm_num) l k m n,tangent 44.75 (by norm_num) p]
  have l := k
  rcases le_total h 16 with k|k
  · linarith only [l,k,e,segment (by norm_num) l k n z,tangent 48.25 (by norm_num) p]
  have l := k
  have i : price 16 + h - 16 ≤ price h := by
    unfold price
    have g : Real.log (16-1) ≤ Real.log (h-1) :=
      Real.log_le_log (by norm_num) (by linarith only [l])
    have j : Real.log 16 ≤ Real.log h := Real.log_le_log (by norm_num) l
    norm_num at g j ⊢
    linarith only [g,j]
  linarith only [l,i,z,e,tangent 57.05 (by norm_num) p]

theorem quadratic_bound (h : ℝ) : 2*h^2+8.05*h ≤ 2*(1.018*h + 1.67)^2 := by
  linarith only [sq_nonneg (h - 0.31244 / 0.036324)]

theorem cooled {Y : ℝ} (p : 0 < Y) (l : 1.5 ≤ h) (e : price h ≤ Y) :
    ((Y/30)⁻¹)^6 * (2*h^2+8.05*h) ≤ 17.53 := by
  have u := power_price p.le l e
  have v := pow_le_pow_left₀ (by linarith only [l]) u 2
  rw [inv_pow,inv_mul_le_iff₀ (by positivity)]
  linarith only [quadratic_bound h,v,pow_nonneg p.le 6]

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
