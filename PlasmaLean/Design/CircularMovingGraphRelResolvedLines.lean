/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedTransform

/-! # Two-sided field lines in the geometrically scaled bounded components -/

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
variable {τ β c e M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x e M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

/-- Frozen-time field lines are global and unique for every starting point.
Their parameter is distinct from the kinetic time of the snapshot. -/
def Lines (B : Space → Space) (Ω : Set Space) : Prop :=
  ODEGlobal.LocallyInvariant B Ω ∧
  ∀ x ∈ Ω, (∃! γ : ℝ → Space, γ 0 = x ∧ IsFieldLine B γ) ∧
    ∀ γ : ℝ → Space, γ 0 = x → IsFieldLine B γ → ∀ t, γ t ∈ Ω

/-- The component is scaled as a set. Its basepoint is the dilated
reference circle, essential when the reference length is large. -/
theorem lines_dilate {B : Space → Space} {U : Set Space} {R Z : ℝ → ℝ → ℝ} {ι : ℝ}
    (l : 0 < Λ) (o : IsOpen U) (c : ContDiffOn ℝ 1 B U)
    (cp : IsCompact (closure (core R Z))) (sub : expand Λ (closure (core R Z)) ⊆ U)
    (m : range (torusMap (Λ • R) (Λ • Z)) ⊆ U)
    (tor : FieldTorus B (Λ • R) (Λ • Z) ι) : Lines B (expand Λ (core R Z)) := by
  have hit (x : Space) :
      x ∈ range (torusMap (Λ • R) (Λ • Z)) ↔ Λ⁻¹ • x ∈ range (torusMap R Z) := by
    rw [range_dilate]
    constructor
    · rintro ⟨y,hy,rfl⟩
      rwa [inv_smul_smul₀ l.ne']
    exact fun h => ⟨_,h,smul_inv_smul₀ l.ne' x⟩
  have inv : ODEGlobal.LocallyInvariant B (expand Λ (core R Z)) := by
    intro u w γ hu hw start d j hj
    have zero : 0 ∈ Icc u w := ⟨hu,hw⟩
    have s : Λ⁻¹ • γ 0 ∈ core R Z := start
    have off := tor.no_crossing o m c zero d
      (fun h => pathComponentIn_subset s ((hit _).mp h))
    have join := ((convex_Icc u w).isPathConnected ⟨0,zero⟩).joinedIn _ zero _ hj
    have k : ContinuousOn (fun i => Λ⁻¹ • γ i) (Icc u w) := by
      have c' : ContinuousOn γ (Icc u w) := fun i hi => (d i hi).continuousAt.continuousWithinAt
      fun_prop
    exact JoinedIn.trans s ((join.map k).mono
      (image_subset_iff.mpr fun i hi h => off i hi ((hit _).mpr h)))
  have compact : IsCompact (closure (expand Λ (core R Z))) := Dilation.scale_compact l cp
  rw [← expand_closure l] at sub
  exact ⟨inv,fun _ i => ODEGlobal.existsUnique_global o c compact sub subset_closure inv i⟩

namespace BalancedPulse
variable (d : BalancedPulse b W S w Λ L F hi rate)

theorem field_lines (q : ToriClear v W w Λ) (t : ℝ) :
    Lines (d.magneticAt t) (expand Λ (core v.pair.R v.pair.z)) ∧
    Lines (d.magneticAt t) (expand Λ (core v.pair.S v.pair.w)) := by
  obtain ⟨_,_,_,_,_,_,_,i,j⟩ := v.confinement
  have op := (d.inner_vacuum t).isOpen
  have cd := (d.inner_vacuum t).contDiffOn.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  have tr := d.transform q t 1 0 0 one_pos
  refine ⟨lines_dilate d.length op cd i.compact ?_ q.first (ι:=v.u₁.ι) ?_,
    lines_dilate d.length op cd j.compact q.inner q.second (ι:=v.u₂.ι) ?_⟩
  · exact fun _ k => q.inner (subset_closure (v.pair.nest k))
  · exact (tr.torus _ (Or.inl rfl)).1
  · exact (tr.torus _ (Or.inr rfl)).1

end BalancedPulse

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
