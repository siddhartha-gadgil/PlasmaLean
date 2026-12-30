/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedFieldChange

/-! # Uniform square-integral bounds for both physical fields -/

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


theorem Majorant.square_scale {j f : Space → ℝ}
    (h : Majorant D (fun a => f a ^ 2) K)
    (pos : ∀ a, 0 ≤ j a) (m : AEStronglyMeasurable j (volume.restrict D))
    (bound : ∀ᵐ a ∂volume.restrict D, j a ≤ C₀ * f a) :
    Majorant D (fun a => j a ^ 2) (C₀^2*K) := by
  apply (h.times (sq_nonneg C₀)).covers (fun _ => sq_nonneg _) (m.pow 2)
  filter_upwards [bound] with a u
  exact (pow_le_pow_left₀ (pos a) u 2).trans_eq (mul_pow _ _ 2)

theorem Measurement.field_cost (r : Measurement d) (h : FieldsCompared d K)
    (ht : t ∈ Icc (0:ℝ) 10) :
    Majorant (vesselSI v Λ) (fun a => ‖r.system.E t a - r.system.E 0 a‖^2)
        ((eScale ε)^2 * (SI.light^3*K)) ∧
    Majorant (vesselSI v Λ) (fun a => ‖r.system.B t a - r.system.B 0 a‖^2)
        ((bScale ε)^2 * (SI.light^3*K)) := by
  have u := (BalancedPulse.field_cost (D:=vesselSI v Λ) h ht).2
  have a := r.field_change ht
  obtain ⟨p,q⟩ := r.field_meas t
  obtain ⟨p',q'⟩ := r.field_meas 0
  exact ⟨u.square_scale (fun _ => norm_nonneg _)
    (p.sub p').norm.aestronglyMeasurable (a.mono fun _ i => i.1),
    u.square_scale (fun _ => norm_nonneg _)
      (q.sub q').norm.aestronglyMeasurable (a.mono fun _ i => i.2)⟩

theorem normalize_length {a K : ℝ} (p : 0 < Λ) (h : a ≤ K*Λ^2) :
    a/(SI.light*Λ)^3 ≤ (K/SI.light^2)/(SI.light*Λ) := by
  have j := light_pos
  exact (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (SI.light*Λ)^3)).trans_eq
    (by field_simp)

theorem Majorant.square_bound {E : Type} [NormedAddCommGroup E] {f : Space → E}
    (h : Majorant D (fun a => ‖f a‖^2) K) (p : 0 < Λ)
    (m : AEStronglyMeasurable f (volume.restrict D)) (b : K ≤ C₀*Λ^2) :
    MeteredRun.SquareBound D (SI.light*Λ) (C₀/SI.light^2) f :=
  ⟨(memLp_two_iff_integrable_sq_norm m).mpr h.integrable, normalize_length p (h.cost.trans b)⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
