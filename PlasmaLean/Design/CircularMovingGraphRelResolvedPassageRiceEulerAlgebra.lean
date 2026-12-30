/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerChart

/-! # Uniform one-sided selectors from bounded kinetic tests -/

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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

variable {Y : SI.System W}

/-- The value of every test has a continuous spatial derivative jointly
in the other two variables. -/
theorem value_smooth {u : Transition.Jet Kinetic.State} (h : u ∈ tests Y i) :
    ContDiff ℝ ∞ u.1 := by
  induction h using Submodule.span_induction with
  | mem w k =>
    obtain ⟨α,φ,ψ,r,s,t,rfl⟩ := k
    simp only [Kinetic.tensor,pairRead]
    fun_prop
  | zero => exact contDiff_const
  | add _ _ _ _ p q => exact p.add q
  | smul a _ _ p => exact contDiff_const.smul p

/-- Rescale in the jet algebra so the `[0,1]` constraint is exact, including
at chamber points omitted from the target observable. -/
theorem bounded_test (Y : SI.System W) (i : Fin 4) {E : Set Kinetic.State}
    (k : IsCompact E) (g : C(Kinetic.State,ℝ))
    (b : ∀ z, g z ∈ Icc (0:ℝ) 1) {ε : ℝ} (p : 0 < ε) :
    ∃ u ∈ tests Y i, ∀ z ∈ E, u.1 z ∈ Icc (0:ℝ) 1 ∧ |u.1 z - g z| ≤ 2*ε := by
  have : CompactSpace E := isCompact_iff_compactSpace.mp k
  obtain ⟨v,r⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (Kinetic.algebra Y i E) (Kinetic.algebra_separates Y i E)
    (fun z => g z.val) (g.continuous.comp continuous_subtypeVal) ε p
  obtain ⟨u,m,q⟩ := v.property
  refine ⟨_,(tests Y i).smul_mem (1+2*ε)⁻¹
    ((tests Y i).add_mem m ((tests Y i).smul_mem ε (Kinetic.closed Y i).one)),?_⟩
  intro z hz
  have h := r ⟨z,hz⟩
  rw [q,Real.norm_eq_abs,abs_lt] at h
  change -ε < u.1 z - g z ∧ u.1 z - g z < ε at h
  obtain ⟨a,d⟩ := b z
  let t := (1+2*ε)⁻¹ * (u.1 z + ε * 1)
  change t ∈ Icc (0:ℝ) 1 ∧ |t - g z| ≤ 2*ε
  have l : 0 < 1+2*ε := by positivity
  have j : (1+2*ε)*t = u.1 z + ε := by
    dsimp only [t]
    rw [mul_inv_cancel_left₀ l.ne',mul_one]
  constructor
  · constructor
    · apply le_of_mul_le_mul_left _ l
      rw [j,mul_zero]; linarith
    apply le_of_mul_le_mul_left _ l
    rw [j,mul_one]; linarith
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ l
    rw [mul_sub,j]
    nlinarith [mul_le_mul_of_nonneg_left d p.le]
  apply le_of_mul_le_mul_left _ l
  rw [mul_sub,j]
  nlinarith [mul_nonneg a p.le]

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
