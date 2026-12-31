/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdEdgeHeight

/-! # Secants for the shifted logarithmic barrier -/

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

theorem reciprocal {a b h : ℝ} (p : 0 < a) (l : a ≤ h) (m : h ≤ b) :
    (b-a)*h⁻¹ ≤ (b-h)*a⁻¹+(h-a)*b⁻¹ := by
  have x := p.trans_le l
  have y := x.trans_le m
  field_simp
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr (l.trans m))
    (sub_nonneg.mpr l)) (sub_nonneg.mpr m)]

theorem secant {a b h : ℝ} (p : 1 < a) (l : a ≤ h) (m : h ≤ b) :
    (b-h)*floor a+(h-a)*floor b ≤ (b-a)*floor h := by
  unfold floor
  simp only [div_eq_mul_inv]
  have q := reciprocal (zero_lt_one.trans p) l m
  have t := reciprocal (sub_pos.mpr p) (by linarith : a - 1 ≤ h - 1)
    (by linarith : h - 1 ≤ b - 1)
  have i := weighted_log (show 0 < a+2 from by linarith) (by linarith : a+2 ≤ h+2)
    (by linarith : h+2 ≤ b+2)
  linarith only [q,t,i]

theorem segment {a b h x y : ℝ} (p : 1 < a) (l : a ≤ h) (m : h ≤ b)
    (s : x ≤ floor a) (t : y ≤ floor b) :
    (b-h)*x+(h-a)*y ≤ (b-a)*floor h :=
  (add_le_add (mul_le_mul_of_nonneg_left s (sub_nonneg.mpr m))
    (mul_le_mul_of_nonneg_left t (sub_nonneg.mpr l))).trans (secant p l m)

theorem tail (h : ℝ) (l : 16 ≤ h) : floor 16 + h - 16 ≤ floor h := by
  have v : Real.log (16+2) ≤ Real.log (h+2) :=
    Real.log_le_log (by norm_num) (by linarith only [l])
  have g := one_div_le_one_div_of_le (by norm_num : 0 < (16:ℝ)) l
  have j := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 16-1) (by linarith : 16-1 ≤ h-1)
  unfold floor
  simp only [div_eq_mul_inv] at g j ⊢
  norm_num at g j v ⊢
  linarith only [g,j,v]

end EdgePrice

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
