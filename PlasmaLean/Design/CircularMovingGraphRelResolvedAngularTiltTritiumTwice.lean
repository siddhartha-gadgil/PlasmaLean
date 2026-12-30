/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltClockAll
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxBalance
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxSource

/-! # Velocity probes with two continuous derivatives -/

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

variable {B₁ D₁ G : ℝ}

theorem regular_two (i : Fin 6) (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    (ch : ContDiff ℝ 2 h) (kh : HasCompactSupport h) :
    Test (Relaxation.trial i a h) ∧ ∀ j, ContDiff ℝ 2 (Relaxation.trial i a h j) := by
  have c (j) : ContDiff ℝ 2 (Relaxation.trial i a h j) := by
    unfold Relaxation.trial
    by_cases e : j = i
    · simp only [ite_eq_left e]
      exact ((Spatial.clock.contDiff.comp contDiff_fst).mul
        ((ca.of_le (by simp)).comp contDiff_snd.fst)).mul
          (ch.comp contDiff_snd.snd)
    simp [e,contDiff_const]
  refine ⟨⟨fun j => (c j).continuous,fun j => ?_⟩,c⟩
  apply HasCompactSupport.intro (Spatial.clock.hasCompactSupport.prod (ka.prod kh))
  intro z hz
  by_contra k
  unfold Relaxation.trial at k
  split at k
  · exact hz ⟨subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_mul k)),
      subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul k)),
      subset_tsupport _ (right_ne_zero_of_mul k)⟩
  exact k rfl

theorem stream_two (ca : ContDiff ℝ ∞ a) (ch : ContDiff ℝ 2 h)
    (ht : t ∈ Icc (0:ℝ) 10) (e : ℝ) (i : Fin 6) (x : Space) (X : Values) :
    streaming masses (charges e) (Relaxation.trial i a h) t x X = place i (term e i a h x X) := by
  ext ⟨j,p⟩
  by_cases k : j = i
  · subst j
    let xx := (ContinuousLinearMap.fst ℝ Space Space).comp (ContinuousLinearMap.snd ℝ ℝ Point)
    let pp := (ContinuousLinearMap.snd ℝ Space Space).comp (ContinuousLinearMap.snd ℝ ℝ Point)
    have dx := (ca.differentiable (by simp) x).hasFDerivAt.comp (t,x,p) xx.hasFDerivAt
    have dp := (ch.differentiable (by simp) p).hasFDerivAt.comp (t,x,p) pp.hasFDerivAt
    have q : fderiv ℝ (fun z : ℝ × Point => a z.2.1 * h z.2.2) (t,x,p) = _ :=
      (dx.mul dp).fderiv
    simp only [place,ite_true]
    rw [Transport.streaming,kick_eq,(trial_near ht i a h x p).fderiv_eq,q]
    rfl
  have l : Relaxation.trial i a h j = 0 := by ext; simp [Relaxation.trial,k]
  simp [Transport.streaming,l,place,k]

theorem motion_two (ca : ContDiff ℝ ∞ a) (ch : ContDiff ℝ 2 h)
    (ht : t ∈ Icc (0:ℝ) 10) (e : ℝ) (i : Fin 6)
    (f : ℝ → Space → Cell) (x : Space) (X : Space → Values) :
    motion e X f (Relaxation.trial i a h) t x = Relaxation.sample i (term e i a h x (X x)) (f t x) := by
  rw [Conduction.Transit.Heat.motion,stream_two ca ch ht,integralTest,placed,Relaxation.sample]

theorem term_two (q : Probe a B₁) (k : ∀ p, ‖h p‖ ≤ D₁)
    (l : ∀ p, ‖fderiv ℝ h p‖ ≤ D₁) (pb : 0 ≤ B₁) (pd : 0 ≤ D₁)
    (e : ℝ) (i : Fin 6) (x p : Space) {X : Values} (g : ‖X.2‖ ≤ G) :
    ‖term e i a h x X p‖ ≤ B₁ * D₁ * (Relaxation.price e G i + 1) * (1+‖X.1‖) := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have s : ‖fderiv ℝ h p (accel e i p X)‖ ≤ D₁ * (Relaxation.price e G i * (1+‖X.1‖)) :=
    ((fderiv ℝ h p).le_opNorm _).trans
      (mul_le_mul (l p) (accel_le e i p g) (norm_nonneg _) pd)
  have t : ‖fderiv ℝ a x (V (masses i) p)‖ ≤ B₁ :=
    ((fderiv ℝ a x).le_opNorm _).trans ((mul_le_of_le_one_right
      (norm_nonneg _) (V_bound (masses_pos i) p)).trans (q.slope _))
  refine (add_le_add (mul_le_mul (q.value x) s (norm_nonneg _) pb)
    (mul_le_mul (k p) t (norm_nonneg _) pd)).trans ?_
  linarith only [mul_nonneg (mul_nonneg pb pd) (norm_nonneg X.1)]


end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
