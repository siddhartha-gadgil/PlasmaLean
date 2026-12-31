/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalRevenueThin
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalBurnFamily

/-! # Matched launches paying for the whole pulse and every prefix -/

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

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}

theorem profitable (J : Gaps u) (x : Zone v.a c 1) (y : Zone v.a c 0.9) (p : 0 < ε) :
    ∃ δ > 0, ∀ r ∈ Ioc (0 : ℝ) δ, ∃ M > 0, ∃ S : ℝ → Ray.MatrixField,
    ∃ b : Family J x (Spatial.chargeUnit ε) M 10,
      Fitted J (thickening r (faces v)) M S ∧ Covers b y ∧
      (∀ w ≥ b.w₀, ∀ᶠ Λ : ℝ in atTop,
        Nonempty (Loaded b (thickening r (faces v)) S w Λ) ∧ M * (w / Λ) ≤ 1 / 2) ∧
      ∀ {w Λ : ℝ} (d : Loaded b (thickening r (faces v)) S w Λ),
        M * (w / Λ) ≤ 1 / 2 → Surplus d y ∧ Reserve d := by
  obtain ⟨C,c,k⟩ := number_cap J x
  obtain ⟨δ,i,h⟩ := Fast.profitable J x y p
  obtain ⟨l,m,g⟩ := thin v c
  refine ⟨min δ l,lt_min i m,?_⟩
  intro r hr
  obtain ⟨M,w,S,b,f,u,x,a⟩ := h r ⟨hr.1,hr.2.trans (min_le_left ..)⟩
  refine ⟨M,w,S,b,f,u,x,?_⟩
  intro w Λ d j
  have op : IsOpen (thickening r (faces v)) := isOpen_thickening
  have bw := (LaunchStress.faces_compact v).isBounded.thickening (δ:=r)
  exact ⟨a d j,reserve d bw op.measurableSet k j (g r ⟨hr.1,hr.2.trans (min_le_right ..)⟩)⟩

end Fast.Charged

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
