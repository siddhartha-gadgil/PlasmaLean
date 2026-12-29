/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedFluxMajorant

/-! # Subtracting the sharp equilibrium from the measured stress -/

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
open MeteredRun Column Rel.Kernel.Local.Reaction Stress
variable {r : Measurement d} {t : ℝ} {g : Radials b y L hi}


def referenceFlux (v : Device τ β) (ε Λ : ℝ) (X Y a : Space) :=
  ⟪Y,Stress.row (permeability ε)
    (v.v.pressure 512696.52288 461426.870592 (Dilation.back (SI.light*Λ) a))
    X (referenceB v ε Λ a)⟫

theorem ExactFields.flux_error (f : ExactFields r K) (g : Radials b y L hi)
    (bd : LaunchCap.Bounds v.v v.H C₀) (ht : t ∈ Icc (0:ℝ) 10)
    {X : Space} (hx : ‖X‖ ≤ 1) {Y : Space → Space} (hy : ∀ a, ‖Y a‖ ≤ 1) :
    ∀ᵐ a ∂volume.restrict (vesselSI v Λ),
      ‖r.fluxSI t X (Y a) a - referenceFlux v ε Λ X (Y a) a‖ ≤ r.major y K C₀ t a := by
  filter_upwards [r.field_change ht] with a u
  obtain ⟨i,j⟩ := f.bound t a
  have e : ‖fieldFlux ε X (Y a) (r.system.E t a)‖ ≤
      eCost ε K * (eScale ε * d.changeNorm t a) := by
    have h := (flux_difference ε hx (hy a) i (f.bound 0 a).1).trans
      (mul_le_mul_of_nonneg_left u.1 (by have := f.nonneg; positivity))
    rwa [(f.fixed _ _ (Or.inl rfl)).1,fieldFlux_zero,sub_zero] at h
  have m : ‖r.system.B t a - referenceB v ε Λ a‖ ≤ bScale ε * d.changeNorm t a +
      2 * baseCap ε C₀ * band v w Λ (Spatial.back a) :=
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add u.2 (f.initial_error bd _))
  have z := (flux_difference (permeability ε)⁻¹ hx (hy a)
    (j.trans (le_max_left _ (baseCap ε C₀))) ((base_bound bd _).trans (le_max_right _ _))).trans
      (mul_le_mul_of_nonneg_left m (by have := f.nonneg; positivity))
  rw [Measurement.fluxSI,referenceFlux,← fieldFlux_row,add_sub_add_comm,
    add_sub_right_comm]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (r.stress_difference g ht hx (hy a) _) e)) z)

theorem sharp_balance (v : Device τ β) (pl : 0 < Λ) (he : 0 < ε)
    (X : Space) {ψ : Space → ℝ} (c : ContDiff ℝ 1 ψ) (k : HasCompactSupport ψ)
    (h : tsupport ψ ⊆ vesselSI v Λ) :
    IntegrableOn (fun a => referenceFlux v ε Λ X (gradient ψ a) a) (vesselSI v Λ) ∧
      (∫ a in vesselSI v Λ, referenceFlux v ε Λ X (gradient ψ a) a) = 0 := by
  let G (a : Space) := Stress.row (permeability ε)
    (v.v.pressure 512696.52288 461426.870592 (Dilation.back (SI.light*Λ) a))
    X (referenceB v ε Λ a)
  have e : (fun a => referenceFlux v ε Λ X (gradient ψ a) a) =
      fun a => fderiv ℝ ψ a (G a) := funext fun _ => inner_gradient_left
  have i : Integrable (fun a => fderiv ℝ ψ a (G a)) ∧ (∫ a, fderiv ℝ ψ a (G a)) = 0 :=
    (initial_balance v.wall pl he).2 X ψ c k h
  rw [e]
  refine ⟨i.1.integrableOn,(setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans i.2⟩
  intro a ha
  rw [fderiv_of_notMem_tsupport ℝ (mt (@h a) ha)]
  rfl

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
