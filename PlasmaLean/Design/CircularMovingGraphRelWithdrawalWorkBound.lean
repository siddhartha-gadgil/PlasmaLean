/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalExact
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossConeSpeed

/-! # The electrical work is supported on the two interface collars -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Withdrawal
open PhotonCost Conduction Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic Column MaxwellGroup

variable {τ b c ε Λ tol t : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)

/-- This cap is independent of the chosen thermal observation ceiling. -/
def fluxCeiling (P : Parameters) (N L : ℝ) := SI.light * (10^20 * phaseCap P N L)

theorem flux_bound (i : Fin 4) (t : ℝ) (z : Space) :
    ‖r.system.flux i t z‖ ≤ fluxCeiling P N L := by
  refine (Gross.Cone.number_speed r.system i t z).trans
    (mul_le_mul_of_nonneg_left ?_ light_pos.le)
  rw [Operation.number r.certified.thermal]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 10^20)
  unfold rawCount
  exact (le_abs_self _).trans ((norm_integral_le_integral_norm _).trans
    ((Window.species_norm i.castSucc.castSucc (r.phase t z)).trans (r.phase_bound t z)))

def workCeiling (P : Parameters) (N L E : ℝ) :=
  (‖SI.charge 2‖ + ‖SI.charge 3‖) * (|E| * fluxCeiling P N L)

theorem work_bound {E : ℝ} {z : Space} (e : ‖r.system.E t z‖ ≤ E) :
    ‖work r t z‖ ≤ workCeiling P N L E := by
  have j (i : Fin 4) :
      ‖r.system.work i t z‖ ≤ ‖SI.charge i‖ * (|E| * fluxCeiling P N L) := by
    rw [SI.System.work,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (e.trans (le_abs_self _)) (flux_bound r i t z) (norm_nonneg _) (abs_nonneg _))
  unfold workCeiling
  rw [add_mul]
  exact (norm_add_le ..).trans (add_le_add (j 2) (j 3))

theorem work_slice (pl : 0 < Λ) (ht : t ∈ Retain.I) {E : ℝ}
    (cap : ∀ᵐ z ∂volume.restrict (vessel d (SI.light*Λ)), ‖r.system.E t z‖ ≤ E) :
    ‖workRate r t‖ ≤ workCeiling P N L E * exposure d (SI.light*Λ) := by
  let V := vessel d (SI.light*Λ)
  let A := collar d.v (SI.light*Λ) (SI.light*13)
  have k : IsCompact A := collar_compact d.v (mul_pos light_pos pl) _
  have j : work r t =ᵐ[volume] A.indicator (work r t) := by
    filter_upwards [Net.off r ht] with z e
    by_cases i : z ∈ A
    · rw [indicator_of_mem i]
    rw [indicator_of_notMem i]
    simp [work,SI.System.work,(e i 2).1,(e i 3).1]
  have h := norm_setIntegral_le_of_norm_le_const_ae
    (f:=work r t) (μ:=volume) (C:=workCeiling P N L E)
    (show volume (V ∩ A) < ⊤ from measure_lt_top_mono inter_subset_right k.measure_lt_top)
    ((ae_restrict_of_ae_restrict_of_subset inter_subset_left cap).mono fun _ e => work_bound r e)
  rw [workRate,integral_congr_ae (ae_restrict_of_ae j),setIntegral_indicator k.measurableSet]
  have p := (norm_nonneg _).trans (flux_bound r 2 t 0)
  exact h.trans (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right k.measure_ne_top)
    (by unfold workCeiling; positivity))

end Withdrawal
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
