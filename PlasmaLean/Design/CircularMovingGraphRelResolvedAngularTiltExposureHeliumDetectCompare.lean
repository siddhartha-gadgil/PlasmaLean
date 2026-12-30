/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumSignal

/-! # Strict comparison for bounded radial weights containing a common low-energy band -/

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


namespace Exposure


namespace Helium
open LaunchStress
open Bath (Direction)
open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open Rel.Collision (Incident)
variable {i : Incident} {p q j : Space} {o : Direction} {a : ℝ}
variable {f : ℝ → ℝ}

variable {G : Space → ℝ} {C : ℝ}

theorem Weight.integrable (w : Weight f) (i : Integrable G) (j : Space) :
    Integrable (fun p => G p * f (kinetic p) * ⟪Average.V Collision.A p,j⟫) := by
  obtain ⟨R,h⟩ := w.probe_bound j
  simp only [mul_assoc]
  exact i.mul_bdd (w.probe_meas j).aestronglyMeasurable (c:=R)
    (ae_of_all _ fun p => h p)

theorem Sign.compare (s : Sign G j) (i : Integrable G) (c : ℝ) (q : 0 < c)
    (m : Measurable f) (b : ∀ x, ‖f x‖ ≤ C)
    (l : ∀ x, c * lowBand x ≤ f x) (g : ∀ x, 2000 ≤ x → f x = 0) :
    reading G j f ≤ c * reading G j lowBand := by
  have u := lowBand_weight
  obtain ⟨A,w⟩ := u.bound
  let h : ℝ → ℝ := fun x => f x - c * lowBand x
  have k : ∀ x, ‖h x‖ ≤ C + ‖c‖ * A := by
    intro x
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    exact add_le_add (b x) (mul_le_mul_of_nonneg_left (w x) (norm_nonneg _))
  have a := s.low h (m.sub (measurable_const.mul u.meas)) ⟨_,k⟩
    (fun x => sub_nonneg.mpr (l x)) (fun x v => by simp [h,g x v,u.off x v])
  have y : Weight f := ⟨m,⟨_,b⟩,fun x => (mul_nonneg q.le (u.pos x)).trans (l x),g⟩
  have e : reading G j h = reading G j f - c * reading G j lowBand := by
    unfold reading
    rw [← integral_const_mul,← integral_sub (y.integrable i j)
      ((u.integrable i j).const_mul c)]
    apply integral_congr_ae
    filter_upwards with p
    unfold h
    ring
  exact sub_nonpos.mp (e ▸ a)

theorem integral_birth (d : BalancedPulse b W S w Λ L F hi rate) :
    ∀ᵐ z : Space, Integrable (fun p : Space => source d 0 (z,4,p)) := by
  filter_upwards [law d] with z a
  have h := (outlet_alpha.regular b.P (atPoint d.profile.data.total z)).2.2.finite
  exact (h.const_mul _).congr (EventuallyEq.symm a.2)

end Helium
end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
