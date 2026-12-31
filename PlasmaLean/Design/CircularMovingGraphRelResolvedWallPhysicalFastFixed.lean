/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastControlled

/-! # Full-space comparison at the fixed preparation and the true reaction law -/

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
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η s : ℝ} {χ : Weight}

def gainFor (b : Family J x (Spatial.chargeUnit ε) M 10) {F : ℝ}
    (hi : Rel.Collision.A+7000 ≤ F) :=
  let a := Sensors.radial _ b.box F hi
  combined b.P (a.theta v.a.p) (a.gain v.a.p b.P)

def LocalError (_d : Loaded b W S w Λ) (L : ℝ) {F : ℝ} (hi : Rel.Collision.A+7000 ≤ F)
    (η : ℝ) (χ : Weight) : Prop :=
  ∃ h : RadialTrial χ,
    Bound (eval χ 0 - radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ)))) η ∧
    (∀ t ∈ Icc (0:ℝ) 10, Truncated L (h.test.density t)) ∧
    ∀ (a : Source (charges (Spatial.chargeUnit ε)) 10 (b.P.loss+shift b.P)
      b.P.A b.N b.Q (gainFor b hi)) t, t ∈ Ioo (0:ℝ) 10 →
        Bound (collision a t (h.test.density t) - timeSlope χ t) η

/-- The comparison factor need not depend on the accuracy of the trial,
the field ceiling, the angular rates, or the delay after launch. -/
theorem Controlled.comparison (f : Controlled d L hi) :
    ∃ M > (0:ℝ), ∀ s ∈ Ioc (0:ℝ) 10, ∀ η > (0:ℝ), ∀ χ : Weight,
    LocalError d L hi η χ →
    ∀ᶠ α : Fin 6 → ℝ in atTop, ∀ r : d.Evolution L hi α, ∀ᶠ n in atTop,
    ∀ t ∈ Icc s (10:ℝ), Bound (Angular.discrepancy (r.run n).f χ t) (η * M) := by
  obtain ⟨C,j⟩ := f
  obtain ⟨K,k,h⟩ := Angular.cost (q:=charges (Spatial.chargeUnit ε)) (T:=10)
    (ρ:=b.P.loss+shift b.P) (M:=b.P.A) (N:=b.N) (P:=b.Q)
    (Lift.physical L (Sensors.radial _ b.box F hi) v.a.p b.P)
  refine ⟨factor₂ K 10,by unfold factor₂; positivity,?_⟩
  intro s hs η p χ a
  obtain ⟨c,start,t,err⟩ := a
  have e := rapid d.profile.data C (Λ*b.R) (by norm_num : (0:ℝ) ≤ 10)
    h k hs p c start t err
  filter_upwards [j,e] with α fields trial r
  have lim : Tendsto r.ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨r.thin,Eventually.of_forall r.pos⟩
  filter_upwards [fields r,lim.eventually trial] with n a b
  exact b (r.run n).full d.profile.data.law a.1 a.2

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
