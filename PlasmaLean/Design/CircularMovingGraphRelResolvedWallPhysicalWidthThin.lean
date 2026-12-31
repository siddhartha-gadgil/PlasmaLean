/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalWidthMargins

/-! # One collar test valid at every admissible width -/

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

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion Fast Fast.Charged

namespace Width
variable {r s t δ l A C : ℝ}

theorem Fixed.restrict (g : Fixed b W S δ) (p : 0 < t) (h : t ≤ δ) : Fixed b W S t :=
  ⟨⟨p,h.trans g.radius.2⟩,fun _ v => g.price _ (Ioc_subset_Ioc_right h v),
    fun a b k => g.sign a b (k.trans h),fun a b k => g.load a b (k.trans h)⟩

theorem Fixed.margins (g : Fixed b W S δ) (bw : Bornology.IsBounded W)
    (m : MeasurableSet W) (cap : NumberCap J x C) (h : M * r ≤ 1 / 2)
    (gain : SmallRim x y C W) (heat : ThinWeighted v C W) (hr : r ∈ Ioc (0 : ℝ) δ) :
    Margins J x y W S r := by
  obtain ⟨⟨p,_⟩,⟨d⟩⟩ := g.endpoint hr
  have f := hr.1
  let a := threshold J x (Spatial.chargeUnit ε) r (S r)
  have e : a / (a / r) = r := by
    change 0 < a at p
    field_simp
  have n : M * (a / (a / r)) ≤ 1 / 2 := by rwa [e]
  exact (tests d f y m).mp
    ⟨surplus d bw m cap n gain,weighted_reserve d bw m cap n heat⟩

/-- The cap and heat tests precede both the launch width and device size. -/
def Prepared (b : Family J x (Spatial.chargeUnit ε) M 10) (y : Zone v.a c 0.9)
    (W : Set Space) (S : ℝ → Ray.MatrixField) (δ : ℝ) :=
  Fitted J W M S ∧ Covers b y ∧ Fixed b W S δ ∧
    ∀ r ∈ Ioc (0 : ℝ) δ, Margins J x y W S r

theorem prepare (J : Gaps u) (o : IsOpen W) (i : faces v ⊆ W) (bw : Bornology.IsBounded W)
    (cap : NumberCap J x C) (gain : SmallRim x y C W) (heat : ThinWeighted v C W) :
    ∃ M S, ∀ ε > (0 : ℝ), ∃ b : Family J x (Spatial.chargeUnit ε) M 10, ∃ δ,
      Prepared b y W S δ := by
  obtain ⟨M,S,δ,g⟩ := geometry J o i
  refine ⟨M,S,?_⟩
  intro ε p
  obtain ⟨b,c,s,a⟩ := g.family x y (Spatial.charge_pos p)
  have m := g.positive
  have r := a.restrict (lt_min a.radius.1 (by positivity : 0 < 1 / 2 / M)) (min_le_left ..)
  refine ⟨b,_,g.fitted,c,r,?_⟩
  intro t h
  have j := (le_min_iff.mp h.2).2
  exact r.margins bw o.measurableSet cap ((le_div_iff₀' m).mp j) gain heat h

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
