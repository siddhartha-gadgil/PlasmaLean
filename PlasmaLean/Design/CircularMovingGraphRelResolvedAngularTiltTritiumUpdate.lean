/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumCompare

/-! # A perturbation of the measured field in the weak equation -/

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

variable {G G' : Space → Space → ℝ} {C R : ℝ}

theorem LocalProbe.update {C' D₀ M₀ : ℝ}
    (l : LocalProbe G U L A C) (l' : LocalProbe G' U L B C')
    (u : IsCompact U) (p : 0 ≤ D₀) (m : ‖V‖ ≤ R) (g : Good r K t) (i : Fin 6)
    (m₀ : 0 ≤ M₀) (q : ∀ z, Box M₀ (r.cells t z))
    (e : ∀ᵐ z, ∀ v, ‖G z v - G' z v‖ ≤ D₀ * (t * ‖V z‖)) :
    ‖score r i G t U - score r i G' t U‖ ≤
      (2 * M₀ * D₀ * budgetPrice U 0 L R) * t := by
  obtain ⟨b,j⟩ := budget_ok (zero_bound (le_refl 0)) u i L m
  have p₀ := g.live.1.le
  rw [score,score,← integral_sub (l.integrable g i u) (l'.integrable g i u)]
  refine (norm_integral_le_of_norm_le (b.const_mul (2*M₀*D₀*t)) ?_).trans ?_
  · filter_upwards [ae_restrict_of_ae e] with z h
    unfold Relaxation.sample
    rw [← integral_sub (sample_finite (G z) (l.supp z) (l.cont z) _ _)
      (sample_finite (G' z) (l'.supp z) (l'.cont z) _ _)]
    let P := closedBall (0:Space) L
    let f := fun v => r.cells t z (i,v) * G z v - r.cells t z (i,v) * G' z v
    have s : (∫ v, f v) = ∫ v in P, f v := by
      rw [← integral_indicator measurableSet_closedBall]
      refine integral_congr_ae ?_
      filter_upwards [species_ae (r.traces.support t z) i] with v m
      by_cases d : v ∈ P
      · rw [indicator_of_mem d]
      rw [indicator_of_notMem d]
      unfold f
      rw [m d,zero_mul,zero_mul,sub_self]
    rw [show _ = _ from s]
    have l := integrableOn_const (μ:=volume) (s:=P) (C:=M₀*(D₀*(t*‖V z‖)))
      (isCompact_closedBall _ _).measure_lt_top.ne
    refine (norm_integral_le_of_norm_le l ?_).trans ?_
    · filter_upwards [ae_restrict_of_ae (species_ae (q z) i)] with v h₁
      unfold f
      rw [← mul_sub,norm_mul,Real.norm_of_nonneg h₁.1]
      exact mul_le_mul h₁.2 (h v) (norm_nonneg _) m₀
    rw [setIntegral_const,smul_eq_mul]
    simp only [budget,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,integral_zero,zero_add]
    have l₁ : ‖V z‖ ≤ 2*(1+‖V z‖^2) := by nlinarith [sq_nonneg (‖V z‖-1)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l₁ p₀) p) m₀)
      (show 0 ≤ volume.real P from ENNReal.toReal_nonneg)).trans_eq (by unfold P; ring)
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left j (by positivity)).trans_eq (by ring)

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
