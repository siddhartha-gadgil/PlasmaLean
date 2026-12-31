/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveResidual
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltClockCurrent

/-! # The current slope at fixed physical geometry -/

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

/-- The rate-independent current term is obtained by transporting the launch once,
with the instantaneous reaction source included. -/
def baseline (r : Physical d L hi α K) :=
  toCurrent (chargeUnit ε) L (driver r)

theorem baseline_unique (r₀ : Physical d L hi a K₀) (r : Physical d L hi α K) :
    baseline r = baseline r₀ := by
  unfold baseline
  apply Lp.ext
  filter_upwards [toCurrent_eq _ L (driver_mem r),toCurrent_eq _ L (driver_mem r₀),
    Measure.ae_ae_of_ae_prod (driver_fixed r₀ r)] with z e j i
  rw [e,j,currentPart,currentPart]
  apply integral_congr_ae
  filter_upwards [i] with y h
  rw [h]

theorem current_six (r₀ : Physical d L hi a K₀) (h : b.Q ≤ L) (q : 0 < η) :
    ∃ σ ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K : ℝ} (r : Physical d L hi α K),
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10), Angular.six α * t ≤ σ →
      ‖t⁻¹ • (r.evolution.J t - entry d) -
        (pulseSlope d.profile.data α t + baseline r₀)‖ ≤ η := by
  let C := Real.sqrt (flowCost (charges (chargeUnit ε)) L)
  have z : 0 < C+1 := by unfold C; positivity
  obtain ⟨σ,j,A⟩ := phase_six_approx r₀ (div_pos q z)
  refine ⟨σ,j,?_⟩
  intro α p K r
  filter_upwards [r.weak_frames,r.traces.slices,r.evolution.whole.current,
    ae_restrict_mem measurableSet_Ioc] with t g k e i ht
  obtain ⟨f,m,u⟩ := g
  have a : ∀ᵐ x, ∀ᵐ y ∂Species.μ, f (x,y) = r.cells t x y :=
    (r.identify (Ioc_subset_Icc_self i) m).mono fun _ v => v.symm
  have s := defect_mem d.profile.data p i.1.le (r.frame_mem m)
  have n := lower_quotient (t:=t⁻¹) (r.frame_mem m)
    (angular_memLp d.profile.data (cubic_measurable α) (cubic_nonneg p) 2 i.1.le)
    (driver_mem r₀) (Eventually.of_forall fun j =>
      (Onset.l1_box ((r.evolution.run (r.evolution.z j)).full.evolution.box t
        (Ioc_subset_Icc_self i))).1) u (div_pos q z).le
    (r.evolution.sample.mono.tendsto_atTop.eventually (A α p r t i.1 ht))
  suffices eq : t⁻¹ • (r.evolution.J t - entry d) =
      pulseSlope d.profile.data α t + toCurrent (chargeUnit ε) L
        (Onset.defect x (chargeUnit ε) (J.state w Λ (S (w/Λ))) α t f) by
    rw [eq,subtract _ _ s (driver_mem r₀),baseline,← add_assoc,add_sub_cancel_left]
    refine (Onset.current_cost _ _ n).trans ?_
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (div_pos q z).le).trans_eq (div_mul_cancel₀ _ z.ne')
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

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
