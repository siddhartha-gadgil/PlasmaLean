/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedStrong
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveDuhamel

/-! # Masking the neutron component of the physical current -/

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

variable {K t : ℝ} {Z : Species.Phase → ℝ}
namespace Wave
open Onset


/-- At source times it suffices to supply a phase representative
for the charged species. The neutron slot can be filled arbitrarily. -/
theorem current_charged_eq (r : Physical d L hi α K) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10),
    ∀ Z : Species.Phase → ℝ, MemLp Z 2 Species.ν →
    (∀ᵐ z, ∀ᵐ p ∂Species.μ, p.1 ≠ 5 → Z (z,p) = r.cells t z p) →
    r.evolution.J t = toCurrent (Spatial.chargeUnit ε) L Z := by
  filter_upwards [r.traces.slices,r.evolution.whole.current] with t g c Z z m
  apply Lp.ext
  filter_upwards [g,c,toCurrent_eq (Spatial.chargeUnit ε) L z,m] with x j k l i
  unfold Transport.stateAt at j
  rw [k,Pulse.sourceMoment,← j,l,currentPart]
  apply integral_congr_ae
  filter_upwards [i,r.traces.support t x] with p y s
  unfold cutoffWeight
  by_cases h : p.1 = 5
  · have a : Species.weight masses (charges (Spatial.chargeUnit ε)) p = 0 := by
      rw [Species.weight,h,show charges (Spatial.chargeUnit ε) 5 = 0 from rfl,zero_smul]
    simp [Set.indicator,a]
  rw [y h]
  by_cases h : p.2 ∈ closedBall (0:Space) L
  · rw [indicator_of_mem (show p ∈ CapLocal.slab L from ⟨mem_univ _,h⟩)]
  rw [s h,zero_smul,zero_smul]

/-- Beyond any fixed positive delay, the plasma current tends to zero
uniformly outside a null set of times, regardless of neutron scattering. -/
theorem charged_current_decay (f : Charged.Controlled d L hi) (j : Isotropic d L hi Y)
    (p : s ∈ Ioo (0:ℝ) 10) (e : 0 < η) :
    ∃ H > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H ≤ α i) →
    ∀ {K} (r : Physical d L hi α K),
    ∀ᵐ t ∂volume.restrict (Ioc s (10:ℝ)), ‖-r.evolution.J t‖ ≤ η := by
  let q := Spatial.chargeUnit ε
  let C := Real.sqrt (flowCost (charges q) L)
  have a : 0 ≤ C := Real.sqrt_nonneg _
  let m := η/(C+1)
  have k : 0 < m := div_pos e (by positivity)
  obtain ⟨H,v,h⟩ := f.strong j p k
  refine ⟨H,v,?_⟩
  intro α n b K r
  have i : Ioc s (10:ℝ) ⊆ Ioc 0 10 := Ioc_subset_Ioc_left p.1.le
  filter_upwards [ae_restrict_of_ae_restrict_of_subset i (current_charged_eq r),
    ae_restrict_mem measurableSet_Ioc] with t g w
  obtain ⟨F,z,y⟩ := h α n b r t (Ioc_subset_Icc_self w)
  let A := (Mild.marked Charged.slots).indicator (F - ⇑(Y t))
  have g₁ : ∀ᵐ x, ∀ᵐ u ∂Species.μ, u.1 ≠ 5 → (A + ⇑(Y t)) (x,u) = r.cells t x u := by
    filter_upwards [y] with x l
    filter_upwards [l] with u j a
    unfold A
    rw [Pi.add_apply,indicator_of_mem (show (x,u) ∈ Mild.marked Charged.slots from a),
      Pi.sub_apply,sub_add_cancel,j]
  have j₁ := z.mem.add (Lp.memLp (Y t))
  rw [norm_neg,g _ j₁ g₁,subtract _ _ j₁ (Lp.memLp (Y t)),
    even_current _ _ j (Ioc_subset_Icc_self (i w)),zero_add,add_sub_cancel_right]
  refine (current_cost _ _ z).trans ?_
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) k.le).trans
    (div_mul_cancel₀ η (by positivity : C+1 ≠ 0)).le

end Wave
end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
