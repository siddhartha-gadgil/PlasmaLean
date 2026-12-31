/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastControlled
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedRate

/-! # Uniform regularization bounds when neutron strength is unrestricted -/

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

namespace Fast.Charged
open Pulse.Retarded Pulse.Retarded.Tail
variable {d : Loaded b W S w Λ} {X C₀ : ℝ} {cut : (Fin 6 → ℝ) → ℝ}

/-- Before choosing the scattering vector we can bound the fields all
the way to the final slice. This concerns every regularizing sequence
representing a given fixed-device solution. -/
def Controlled (d : Loaded b W S w Λ) (L : ℝ) {F : ℝ}
    (hi : Rel.Collision.A+7000 ≤ F) : Prop :=
  ∃ C : ℝ, ∃ H > (0:ℝ), ∀ α : Fin 6 → ℝ,
    (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H ≤ α i) → ∀ r : d.Evolution L hi α,
    ∀ᶠ n in atTop, FieldsAt (Species.E (r.k n) (by norm_num : (0:ℝ) ≤ 10) (r.run n).u)
      (Species.B (r.k n) (by norm_num : (0:ℝ) ≤ 10) (r.run n).D (r.run n).u) C 10 ∧
      ∀ t ∈ Icc (0:ℝ) 10, Angular.Truncated L ((r.run n).f t)

theorem of_common (bd : LaunchCap.Bounds v.v v.H C₀)
    (q : b.Q < L) (z : 0 ≤ X)
    (slack : b.Q + 10*(‖charges (Spatial.chargeUnit ε)‖*X) < L)
    (pos : ∀ α, (∀ i, 0 ≤ α i) → 0 < cut α)
    (h : FixedCommon v d.width d.length (Spatial.chargeUnit ε) 10 (by norm_num)
      b.P b.P₀ b.R b.N b.Q L (Sensors.radial _ b.box F hi)
      (fun α => ∀ i, 0 ≤ α i) C₀ X cut) :
    Controlled d L hi := by
  obtain ⟨_,_,_,_,_,_,_,hq,hc⟩ := b.compatible
  have pq : 1 ≤ b.Q :=
    (show (1:ℝ) ≤ 215000 by norm_num).trans ((le_max_left _ _).trans hc)
  obtain ⟨J,j,B,u,m⟩ := h.rapid_span z slack bd q pq hq d.profile.data.total
  obtain ⟨Z,_,_,_,_,c⟩ := h
  refine ⟨(‖Transport.electric‖+‖Transport.magnetic‖)*Z,J,j,?_⟩
  intro α g a r
  filter_upwards [r.thin.eventually (ge_mem_nhds u),
      r.thin.eventually (ge_mem_nhds (pos α g))] with n k l
  have p := m α g (fun i hi => a i (by rintro rfl; exact hi rfl)) (r.unit n) (r.pos n) k (r.pos n) k l (r.run n)
  exact run_fields (r.run n) bd (r.unit n) p
    (c α g (r.unit n) (r.pos n) l (r.run n)).2.1

end Fast.Charged

/-- One momentum chamber suffices before varying the size and the
scattering rates, as long as launch preparation is possible. -/
theorem charged_controlled (b : Family J x (Spatial.chargeUnit ε) M 10) (pw : 0 < w) :
    ∃ L₀ > b.Q+2, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
    ∀ {Λ : ℝ} {W : Set Space} {D : ℝ → Ray.MatrixField} (d : Loaded b W D w Λ),
      Fast.Charged.Controlled d L hi := by
  obtain ⟨_,bd⟩ := v.cap
  obtain ⟨_,_,_,_,_,_,_,hq,hc⟩ := b.compatible
  have pq : 1 ≤ b.Q :=
    (show (1:ℝ) ≤ 215000 by norm_num).trans ((le_max_left _ _).trans hc)
  obtain ⟨X,px,g⟩ := fixed_uniform bd pw (by norm_num : (0:ℝ) < 10)
    pq hq b.box (Spatial.chargeUnit ε) b.R
  let L₀ := b.Q+3 + 10*(‖charges (Spatial.chargeUnit ε)‖ * X)
  have q₀ : b.Q+2 < L₀ := by
    unfold L₀
    linarith [mul_nonneg (norm_nonneg (charges (Spatial.chargeUnit ε))) px]
  refine ⟨L₀,q₀,?_⟩
  intro L l F _ hi Λ W D d
  have q : b.Q < L := by linarith
  have slack : b.Q + 10*(‖charges (Spatial.chargeUnit ε)‖ * X) < L := by unfold L₀ at l; linarith
  obtain ⟨cut,k,prior⟩ := g L (q₀.trans_le l) F hi
  exact Fast.Charged.of_common bd q px slack k (prior d.length)

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
