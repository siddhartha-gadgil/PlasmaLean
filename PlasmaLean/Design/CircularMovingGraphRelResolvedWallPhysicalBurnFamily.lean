/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalBurnMargin
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBalancedTen

/-! # Nonvacuity of the fixed-launch gain criterion -/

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
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint

theorem profitable (J : Gaps u) (x : Zone v.a c 1) (y : Zone v.a c 0.9) (p : 0 < ε) :
    ∃ δ > 0, ∀ r ∈ Ioc (0 : ℝ) δ, ∃ M > 0, ∃ S : ℝ → Ray.MatrixField,
    ∃ b : Family J x (Spatial.chargeUnit ε) M 10,
      Fitted J (thickening r (faces v)) M S ∧ Covers b y ∧
      (∀ w ≥ b.w₀, ∀ᶠ Λ : ℝ in atTop,
        Nonempty (Loaded b (thickening r (faces v)) S w Λ) ∧ M * (w / Λ) ≤ 1 / 2) ∧
      ∀ {w Λ : ℝ} (d : Loaded b (thickening r (faces v)) S w Λ),
        M * (w / Λ) ≤ 1 / 2 → Surplus d y := by
  obtain ⟨C,c,k⟩ := number_cap J x
  obtain ⟨δ,i,h⟩ := small_rim x y c
  refine ⟨δ,i,?_⟩
  intro r hr
  have op : IsOpen (thickening r (faces v)) := isOpen_thickening
  have bw := (LaunchStress.faces_compact v).isBounded.thickening (δ:=r)
  obtain ⟨M,S,g⟩ := fitted J op (self_subset_thickening hr.1 _)
  obtain ⟨A,R,a⟩ := Column.shared x y
  obtain ⟨b,m,q⟩ :=
    family_cover J x (Spatial.charge_pos p) (by norm_num : (0:ℝ) < 10) M A R
  refine ⟨M,g.positive,S,b,g,⟨A,R,a,m,q⟩,?_,fun d e =>
    surplus d bw op.measurableSet k e (h r hr)⟩
  intro w l
  filter_upwards [load b g l, eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (2*M*w)] with Λ n j a
  refine ⟨n,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ j]
  linarith only [a]

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
