/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumSign

/-! # Integrated phase bounds for comparisons at fixed component rates -/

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

def budget (H : Species.Phase → ℝ) (i : Fin 6) (R : ℝ) (A : MaxwellGroup.State)
    (z : Space) : ℝ :=
  (∫ p : Space, (H (z,i,p))^2) + volume.real (closedBall (0:Space) R) * (1+‖A z‖^2)

def budgetPrice (U : Set Space) (K R C : ℝ) : ℝ :=
  K^2 + volume.real (closedBall (0:Space) R) * (volume.real U + C^2)

theorem budget_ok (h : Angular.Bound H K) (u : IsCompact U) (i : Fin 6) (R : ℝ)
    {C : ℝ} (b : ‖A‖ ≤ C) :
    IntegrableOn (budget H i R A) U ∧
    (∫ z in U, budget H i R A z) ≤ budgetPrice U K R C := by
  have a := (slot_mem h.mem i).integrable_sq
  have y : (∫ z, (Angular.slot H i z)^2) ≤ K^2 := by
    refine le_trans ?_ h.integral
    rw [slot_square h.mem]
    exact Finset.single_le_sum (f:=fun i => ∫ z, (Angular.slot H i z)^2)
      (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)
  have c : IntegrableOn (fun _ => (1:ℝ)) U := integrableOn_const u.measure_lt_top.ne
  have m : Integrable (fun z => ‖A z‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp A).aestronglyMeasurable).mp (Lp.memLp A)
  have z : Integrable (fun z : Space => ∫ p : Space, (H (z,i,p))^2) :=
    a.integral_prod_left
  refine ⟨z.integrableOn.add ((c.add m.integrableOn).const_mul _),?_⟩
  unfold budget budgetPrice
  have l : IntegrableOn (fun z => volume.real (closedBall (0:Space) R) * (1+‖A z‖^2)) U :=
    (c.add m.integrableOn).const_mul _
  rw [integral_add z.integrableOn l,
    integral_const_mul,integral_add c m.integrableOn,setIntegral_const,smul_eq_mul,mul_one]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) ENNReal.toReal_nonneg)
  · refine le_trans (integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _) z) ?_
    exact (integral_prod _ a).symm.trans_le y
  refine (integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => sq_nonneg _)
    m).trans ?_
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) b 2)
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact le_of_eq (integral_congr_ae (ae_of_all _ fun z => (real_inner_self_eq_norm_sq _).symm))

theorem budget_nonneg (U : Set Space) (K R C : ℝ) : 0 ≤ budgetPrice U K R C := by
  unfold budgetPrice
  positivity

theorem slice_le {f : Space → ℝ} {z : Space} {R q : ℝ}
    (p : 0 ≤ q) (a : Integrable (fun v : Space => (H (z,i,v))^2))
    (k : ∀ᵐ v, R < ‖v‖ → f v = 0)
    (h : ∀ᵐ v, ‖f v‖ ≤ q * (‖H (z,i,v)‖ * (1+‖A z‖))) :
    ‖∫ v, f v‖ ≤ q * budget H i R A z := by
  let P := closedBall (0:Space) R
  have c : IntegrableOn (fun _ => 1 + ‖A z‖^2) P :=
    integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  have e : (∫ v, f v) = ∫ v in P, f v := by
    rw [← integral_indicator measurableSet_closedBall]
    refine integral_congr_ae ?_
    filter_upwards [k] with v hv
    by_cases b : v ∈ P
    · rw [indicator_of_mem b]
    rw [indicator_of_notMem b,hv (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr b))]
  rw [e]
  refine (norm_integral_le_of_norm_le ((a.integrableOn.add c).const_mul q) ?_).trans ?_
  · filter_upwards [ae_restrict_of_ae h] with v hv
    refine hv.trans (mul_le_mul_of_nonneg_left ?_ p)
    simp only [Pi.add_apply,Real.norm_eq_abs]
    nlinarith [sq_abs (H (z,i,v)),sq_nonneg (|H (z,i,v)| - 1),
      sq_nonneg (|H (z,i,v)| - ‖A z‖)]
  simp only [Pi.add_apply,integral_const_mul]
  rw [integral_add a.integrableOn c,setIntegral_const,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ fun _ => sq_nonneg _) a) le_rfl) p

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
