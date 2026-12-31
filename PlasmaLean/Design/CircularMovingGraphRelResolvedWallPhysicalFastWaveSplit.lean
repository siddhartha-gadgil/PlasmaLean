/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveEntry
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastOpeningLaw

/-! # The two current channels at a fixed device -/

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

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

/-- The spin approximation is only needed at almost every time. The
representative may be chosen separately on each slice. -/
def Spins (r : Physical d L hi α K) (t C : ℝ) : Prop :=
  ∃ f : Species.Phase → ℝ, (∀ᵐ x, ∀ᵐ y ∂Species.μ, f (x,y) = r.cells t x y) ∧
    Angular.Bound (f - spin x (chargeUnit ε) (J.state w Λ (S (w/Λ))) α t) (t*C)

theorem spin_current (h : b.Q ≤ L) (p : ∀ i, 0 ≤ α i) (r : Physical d L hi α K) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10), ∀ C : ℝ, Spins r t C →
      ‖t⁻¹ • (r.evolution.J t - entry d) - pulseSlope d.profile.data α t‖ ≤
        C * Real.sqrt (flowCost (charges (chargeUnit ε)) L) := by
  filter_upwards [r.traces.slices,r.evolution.whole.current,ae_restrict_mem measurableSet_Ioc]
    with t k e i C q
  obtain ⟨f,a,b⟩ := q
  have n : Angular.Bound (Onset.defect x (chargeUnit ε)
      (J.state w Λ (S (w/Λ))) α t f) C := by
    have z := b.smul t⁻¹
    rw [abs_of_pos (inv_pos.mpr i.1),inv_mul_cancel_left₀ i.1.ne'] at z
    exact z
  have s := n.mem
  suffices z : t⁻¹ • (r.evolution.J t - entry d) =
      pulseSlope d.profile.data α t + toCurrent (chargeUnit ε) L
        (Onset.defect x (chargeUnit ε) (J.state w Λ (S (w/Λ))) α t f) by
    rw [z,add_sub_cancel_left]
    exact Onset.current_cost _ _ n
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul t⁻¹ (r.evolution.J t - entry d),
    Lp.coeFn_sub (r.evolution.J t) (entry d),
    Lp.coeFn_add (pulseSlope d.profile.data α t) (toCurrent (chargeUnit ε) L _),pulseSlope_ae d.profile.data p i.1,
    toCurrent_eq (chargeUnit ε) L s,Onset.sections s,a,k,e,present d,
    Species.current_eq masses (charges (chargeUnit ε)) masses_pos d.profile.data.total,
    Measure.ae_ae_of_ae_prod d.profile.data.law,
    (Species.weighted_int masses (charges (chargeUnit ε)) masses_pos
      d.profile.data.total).prod_right_ae] with z g w₀ y v u q o b₁ b₂ b₃ b₄ b₅ b₆
  unfold Transport.stateAt at b₁
  rw [g,Pi.smul_apply,w₀,Pi.sub_apply,b₂,b₃,b₄,y,Pi.add_apply,v,u,Pulse.sourceMoment,← b₁]
  exact integrated_split d.profile.data (margin h) p i.1 _ o (r.traces.support t z) b₅ b₆ q

theorem current_uniform (d : Loaded b W S w Λ) (h : b.Q ≤ L)
    (hi : Rel.Collision.A + 7000 ≤ F) :
    ∃ T ∈ Ioc (0:ℝ) 1, ∃ C > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      ‖t⁻¹ • (r.evolution.J t - entry d) - pulseSlope d.profile.data α t‖ ≤ C := by
  obtain ⟨T,i,C,p,g⟩ := opening_law d h hi
  refine ⟨T,i,C * Real.sqrt (flowCost (charges (chargeUnit ε)) L)+1,by positivity,?_⟩
  intro α a K r
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc_right (i.2.trans (by norm_num : (1:ℝ) ≤ 10))) (spin_current h a r)]
      with t q z
  exact (z C (g α a r t (Ioc_subset_Icc_self q))).trans (le_add_of_nonneg_right zero_le_one)

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
