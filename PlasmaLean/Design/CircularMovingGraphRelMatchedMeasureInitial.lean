/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureSquare
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakCommonLaunch

/-! # Ballwise phase comparison with the exact radial histories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Rel.Mild Kernel
open Mild.Pulse Mild.Pulse.Discrepancy.Exterior Mild.Pulse.Exterior
open Mollifier
open scoped Classical
namespace Resolved
variable {τ β c e w Λ Rₘ C K D J₀ r ε L T : ℝ}
  {v : Device τ β} {u : Traces v} {J : Gaps u}
  {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : Ray.MatrixField}
  {a : Profile J x e w Λ Rₘ C K D S}
  {b z : Space} {Y : Pulse.Exterior.Profile}

/-- The initial datum in the cone estimates is the very same L¹ class
as in the Maxwell dynamics. This is a finite-length estimate. -/
theorem Profile.initial_bound (a : Profile J x e w Λ Rₘ C K D S)
    (p : 0 < w) (l : 0 < Λ) (d : 0 < D) (pr : 0 ≤ r)
    (h : Clear v w Λ r (b+z))
    (e₀ : value Y 0 = distribution x (LaunchStress.step v (Λ⁻¹ • (b+z)))) :
    phaseDistance b z r a.data.total Y 0 ≤ cost x Rₘ r * (D * (w/Λ))^2 :=
  a.square pr e₀ (fun _ ht => (a.ball_compare h p l d ht).1)

theorem Profile.initial_zero (a : Profile J x e w Λ Rₘ C K D S)
    (p : 0 < w) (l : 0 < Λ) (d : 0 < D) (pr : 0 ≤ r)
    (h : Clear v w Λ r (b+z)) (g : ∀ t ∈ ball (b+z) r, S (Λ⁻¹ • t) = 0)
    (e₀ : value Y 0 = distribution x (LaunchStress.step v (Λ⁻¹ • (b+z)))) :
    phaseDistance b z r a.data.total Y 0 = 0 := by
  have u := a.square (b:=b) (z:=z) (B:=0) pr e₀ (by
    intro t ht y
    rw [(a.ball_compare h p l d ht).2 (g t ht),sub_self,abs_zero])
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at u
  exact le_antisymm u (integral_nonneg fun _ => sq_nonneg _)

open Column

theorem radial_origin {a : Preparation} {κ N : ℝ} {z : Zone a κ N} (i : Inventory z) :
    value i.profile 0 = distribution z N := by
  have f : Continuous (value i.profile 0) := i.joint.comp (continuous_const.prodMk continuous_id)
  have h := i.cell_ae 0
  rw [i.origin 1] at h
  exact Measure.eq_of_ae_eq (h.symm.trans (seedCell_ae _)) f (dist_cont z N)

def background (ix : Inventory x) (iy : Inventory y) (z : Space) :=
  if z ∈ Mollifier.inside v then ix.profile else if z ∈ outsideRegion v then iy.profile else 0

theorem background_origin (ix : Inventory x) (iy : Inventory y) (z : Space) :
    value (background ix iy z) 0 = distribution x (LaunchStress.step v z) := by
  unfold background LaunchStress.step
  split
  · exact radial_origin ix
  split
  · exact (radial_origin iy).trans (Stability.Peak.distribution_fixed x y _)
  ext u
  simp [value,distribution]

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
