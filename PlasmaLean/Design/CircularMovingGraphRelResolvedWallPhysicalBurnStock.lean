/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalBurnDensity

/-! # A single number bound before choosing either scale or the support of the stress -/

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

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast
variable {n P m₀ C l H : ℝ} {z : Space} {A : Space →ₗ[ℝ] Space}

/-- This ceiling is fixed before the width of the transition, the
correction constant, the charge, the apparatus size or the rates. -/
def NumberCap (J : Gaps u) (x : Zone v.a c 1) (C : ℝ) : Prop :=
  ∀ {ε w Λ M : ℝ} {S : ℝ → Ray.MatrixField} {W : Set Space}
    {b : Family J x (Spatial.chargeUnit ε) M 10} (_d : Loaded b W S w Λ),
    M * (w / Λ) ≤ 1 / 2 → ∀ z : Space,
      (∫ p : Space, launch x (Spatial.chargeUnit ε)
        (J.state w Λ (S (w / Λ))) (z, 2, p)) ≤ C

theorem number_cap (J : Gaps u) (x : Zone v.a c 1) : ∃ C > 0, NumberCap J x C := by
  obtain ⟨m,_,q,r⟩ := (calibrated x).total_bounds
  obtain ⟨A,_,f⟩ := J.first.uniform
  obtain ⟨B,_,g⟩ := J.last.uniform
  let N := max (max A B) 1
  have i : Extension N J.F := f _ ((le_max_left ..).trans (le_max_left ..))
  have o : Extension N J.G := g _ ((le_max_right ..).trans (le_max_left ..))
  let H := max 32 28.8 + N
  have h : 0 < H := add_pos (lt_max_of_lt_left (by norm_num))
    (zero_lt_one.trans_le (le_max_right ..))
  have cp := ceiling_pos
  refine ⟨3 * H * Matched.ceiling / (2*m),by positivity,?_⟩
  intro ε w Λ M S W b d e z
  have p := div_pos d.width d.length
  have j := Mollifier.range p (outsideRegion v) (Λ⁻¹ • z)
  have q₀ := cold_range j
  obtain ⟨a,b⟩ := scalar_data J (T:=S (w / Λ)) d.length w z
  have l := trial_bound (a:=32) (b:=28.8) v.v.dom.nested i o p (Λ⁻¹ • z)
  have hp := (mul_nonneg (by norm_num : (0:ℝ) ≤ min 32 28.8) j.1).trans l.1
  rw [launch_integral x _ _ (q₀.1.trans_eq a.symm),a,b]
  exact number_le _ j hp l.2 h.le q (r _ (Ioc_subset_Icc_self q₀)).1 e
    (d.stress.bound (Λ⁻¹ • z))

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
