/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumRates
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVacuumGateNumber

/-! # Control of activation near the dilute edge -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Tritium
open Relaxation Conduction.Transit.Heat Sample Transport Rel.Average
open Rel.Transfer Rel.Kernel.Local.Reaction
variable {a h g : Space → ℝ} {i : Fin 6}

variable {β' : Fin 6 → ℝ} {dd : BalancedPulse b W S w Λ L F hi (fun i z => β' i/z^3)}
  {r : Measurement dc} {r' : Measurement dd} {U : Set Space} {H : Species.Phase → ℝ}

def coldThreshold (L : ℝ) : ℝ :=
  0.3/(volume.real (closedBall (0:Space) L)+1)

theorem coldThreshold_pos (L : ℝ) : 0 < coldThreshold L := by
  unfold coldThreshold
  positivity

theorem budget_pos (H : Species.Phase → ℝ) (i : Fin 6) (R : ℝ) (A : MaxwellGroup.State)
    (z : Space) : 0 ≤ budget H i R A z := by
  unfold budget
  exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity)

theorem Good.count (g : Good r K t) (q : α 2 = 0) :
    ∀ᵐ z, (∀ p, launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (z,2,p) ≤ coldThreshold L) →
      rawCount (r.cells t z) 2 ≤ 0.3 + t * budget (remainder r t) 2 L 0 z := by
  let P := closedBall (0:Space) L
  have c : IntegrableOn (fun _ => coldThreshold L) P :=
    integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  filter_upwards [g.electron q,(slot_mem g.bound.mem 2).integrable_sq.prod_right_ae] with z h j
  intro u
  let f := fun p => r.cells t z (2,p)
  let H := fun p => remainder r t (z,2,p)
  have y : Integrable (fun p => (H p)^2) := j
  have e : rawCount (r.cells t z) 2 = ∫ p in P, f p := by
    rw [← integral_indicator measurableSet_closedBall]
    refine integral_congr_ae ?_
    filter_upwards [species_ae (r.traces.support t z) 2] with p hv
    by_cases b : p ∈ P
    · rw [indicator_of_mem b]
    rw [indicator_of_notMem b,hv b]
  have p := g.live.1.le
  rw [e]
  have i : IntegrableOn (fun p => t*(H p)^2) P := y.integrableOn.const_mul t
  have o : IntegrableOn (fun _ => t) P :=
    integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  have m : IntegrableOn (fun p => coldThreshold L + t + t*(H p)^2) P := (c.add o).add i
  refine (integral_mono_of_nonneg ?_ m ?_).trans ?_
  · filter_upwards [ae_restrict_of_ae (species_ae (r.traces.box t z) 2)] with v hv
    exact hv.1
  · filter_upwards [ae_restrict_of_ae h] with v hv
    change r.cells t z (2,v) ≤ _
    rw [hv,add_assoc]
    exact add_le_add (u _) (by
      change t*H v ≤ t+t*(H v)^2
      rw [← mul_one_add]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (H v-1)]) p)
  have m' : IntegrableOn (fun _ => coldThreshold L + t) P := c.add o
  rw [integral_add m' i,integral_add c o,setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul,integral_const_mul,add_assoc]
  refine add_le_add ?_ ?_
  · unfold coldThreshold P
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have x := integral_mono_measure (Measure.restrict_le_self (s:=P))
    (ae_of_all _ fun _ => sq_nonneg _) y
  unfold budget
  change _ ≤ t*((∫ p, (H p)^2) + volume.real P * (1+‖(0:MaxwellGroup.State) z‖^2))
  rw [add_comm,mul_comm (volume.real P),← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add x
    (le_mul_of_one_le_right ENNReal.toReal_nonneg (le_add_of_nonneg_right (sq_nonneg _)))) p

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
