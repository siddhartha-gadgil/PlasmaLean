/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalReadout

/-! # Initial electron count measured across the entire physical vessel -/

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

theorem electron_lipschitz : LipschitzWith 1 (fun u => rawCount u 2) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  have i (w : Cell) : Integrable (fun x => w (2,x)) :=
    Measure.ae_count_iff.mp (L1.integrable_coeFn w).prod_right_ae 2
  rw [dist_eq_norm,dist_eq_norm,rawCount,rawCount,← integral_sub (i u) (i v),
    NNReal.coe_one,one_mul]
  refine le_trans ?_ (Window.species_norm 2 (u-v))
  apply norm_integral_le_of_norm_le (i (u-v)).norm
  filter_upwards [species_ae (Lp.coeFn_sub u v) 2] with p e
  rw [e,Pi.sub_apply]

variable {τ b c ε Λ tol t : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)

def initial := reading r (fun u => rawCount u 2) 0

theorem initial_error (p : 0 < Λ) :
    |initial r - (coreMass d (SI.light*Λ) + shellMass d (SI.light*Λ))| ≤
      3*(max (phaseCap P N L) 1) * exposure d (SI.light*Λ) := by
  have h : (0:ℝ) ∈ Retain.I := by norm_num [Retain.I]
  have e {n : ℝ} (z : Zone d.a c n) : rawCount ((inventory z).cell 0) 2 = n :=
    (show Measurements z ((inventory z).cell 0) 0 from (inventory z).test h).electron h
  have z : rawCount 0 2 = 0 := by
    exact integral_eq_zero_of_ae (species_ae (Lp.coeFn_zero ℝ 1 Species.μ) 2)
  have n (w : Cell) : ‖rawCount w 2‖ ≤ ‖w‖ := by
    simpa only [z,sub_zero,NNReal.coe_one,one_mul] using electron_lipschitz.norm_sub_le w 0
  have m : StronglyMeasurable (r.phase 0) :=
    ((Distributed.cells r).si.meas.comp_measurable
      (show Measurable (fun z : Space => ((0:ℝ),z)) from
        measurable_const.prodMk measurable_id))
  have j := reading_error r p h (f:=fun w => rawCount w 2) (X:=1) (Y:=1)
    (K:=max (phaseCap P N L) 1) ((electron_lipschitz.continuous.comp_stronglyMeasurable m).measurable)
    (fun x => (n _).trans ((r.phase_bound 0 x).trans (le_max_left ..)))
    (by rw [norm_one]; exact le_max_right ..)
    (le_trans (by norm_num) (le_max_right ..)) z (e x) (by rw [e y,mul_one])
  simpa only [initial,mul_one] using j

end Withdrawal
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
