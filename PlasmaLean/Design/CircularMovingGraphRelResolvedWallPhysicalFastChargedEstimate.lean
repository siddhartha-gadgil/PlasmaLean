/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedFields
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFixed

/-! # Regularized isotropy with arbitrary neutron scattering -/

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
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Charged

/-- The estimate holds simultaneously for all nonnegative neutron rates
and all sufficiently large charged-species rates. The latter need not be
comparable with one another. -/
theorem Controlled.estimate (f : Controlled d L hi) (i : Independent (gainFor b hi)) :
    ∃ C > (0:ℝ), ∀ s ∈ Ioc (0:ℝ) 10, ∀ η > (0:ℝ), ∀ χ : Weight,
    LocalError d L hi η χ →
    ∃ H > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H ≤ α i) →
    ∀ r : d.Evolution L hi α, ∀ᶠ n in atTop, ∀ t ∈ Icc s (10:ℝ),
      Bound ((Mild.marked slots).indicator (Angular.discrepancy (r.run n).f χ t)) (η * C) := by
  obtain ⟨C,H,h,j⟩ := f
  obtain ⟨K,k,g⟩ := Angular.cost (q:=charges (Spatial.chargeUnit ε)) (T:=10)
    (ρ:=b.P.loss+shift b.P) (M:=b.P.A) (N:=b.N) (P:=b.Q)
    (lift (Lift.physical L (Sensors.radial _ b.box F hi) v.a.p b.P))
  refine ⟨factor₂ K 10,by unfold factor₂; positivity,?_⟩
  intro s hs η p χ v₀
  obtain ⟨c,z,t,err⟩ := v₀
  obtain ⟨a⟩ := b.source F hi
  have e := rapid d.profile.data C (Λ*b.R) (by norm_num : (0:ℝ) ≤ 10)
    g k hs p (trial c) (start z)
    (fun u h => by rw [density c]; exact erase_truncated (t u h))
    (fun b u h => i.residual c a b u (err a u h))
  obtain ⟨H',_,o⟩ := large e
  refine ⟨max H H',lt_max_of_lt_left h,?_⟩
  intro α p m r
  have fields := j α p (fun i l => (le_max_left ..).trans (m i l)) r
  have test := o α (fun i l => (le_max_right ..).trans (m i l))
  have lim : Tendsto r.ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨r.thin,Eventually.of_forall r.pos⟩
  filter_upwards [fields,lim.eventually test] with n e a t ht
  have q := i.pulse rfl (measurable (replace α)) (rates α) (r.run n).full
  have l := a q (start_eq d.profile.data.law) e.1
    (fun u l => erase_truncated (e.2 u l)) t ht
  exact l.congr (discrepancy _ _ _)

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
