/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumAverage

/-! # An odd tritium moment vanishes on the whole angular orbit -/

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
open _root_.PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Relaxation Conduction.Transit.Heat Sample Transport Rel.Average
open Rel.Transfer Rel.Kernel.Local.Reaction
variable {a h g : Space → ℝ} {i : Fin 6}

variable {β' : Fin 6 → ℝ} {dd : BalancedPulse b W S w Λ L F hi (fun i z => β' i/z^3)}
  {r : Measurement dc} {r' : Measurement dd} {U : Set Space} {H : Species.Phase → ℝ}

variable {G G' : Space → Space → ℝ} {C R : ℝ}

variable {σ : ℝ}

theorem orbit_integral (d : BalancedPulse b W S w Λ L F hi rate)
    (t : ℝ) (z : Space) (n : ∀ v, h (-v) = -h v) :
    (∫ v : Space, Angular.angular x (chargeUnit ε) (J.state w Λ (S (w/Λ))) rate t (z,1,v) *
      h v) = 0 := by
  let f := fun v => Angular.angular x (chargeUnit ε) (J.state w Λ (S (w/Λ))) rate t (z,1,v) *
    h v
  have q : (fun v => f (-v)) = fun v => -f v := by
    funext v
    simp only [f,orbit_even d,n,mul_neg]
  have j := congrArg (fun g => ∫ y : Space, g y) q
  change (∫ y, f (-y)) = ∫ y, -f y at j
  rw [integral_neg_eq_self,integral_neg] at j
  change (∫ y, f y) = 0
  linarith

theorem Good.odd (s : Good r K t) (p : ∀ i, 0 ≤ α i)
    (n : ∀ v, h (-v) = -h v) (ka : HasCompactSupport a)
    (ch : Continuous h) (kh : HasCompactSupport h)
    (p₀ : 0 ≤ C) (p₁ : 0 ≤ R) (b₁ : ∀ z, ‖a z‖ ≤ C) (b₂ : ∀ z, ‖h z‖ ≤ R)
    (R₁ : ℝ) (u : ∀ z, R₁ < ‖z‖ → h z = 0) :
    ‖Relaxation.moment 1 a h r.cells t‖ ≤ C*R*budgetPrice (tsupport a) K R₁ 0*t := by
  let F := Angular.angular x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (fun i z => α i/z^3) t
  let H := remainder r t
  have op : IsCompact (tsupport a) := ka
  obtain ⟨i,j⟩ := budget_ok s.bound op 1 R₁ (A:=0) (C:=0) (by simp)
  have pt := s.live.1
  rw [tensor_eq ka r,score]
  refine (norm_integral_le_of_norm_le (i.const_mul (C*R*t)) ?_).trans ?_
  · filter_upwards [ae_restrict_of_ae (s.component 1),
      ae_restrict_of_ae (slot_mem s.bound.mem 1).integrable_sq.prod_right_ae] with z g o
    have w : Continuous (Angular.slot F 1) := ((angular_test dc.profile.data p s.live.1).smooth 1).continuous
    have cs : Continuous (fun v => F (z,1,v)) := by
      change Continuous (Angular.slot F 1 ∘ (fun v : Space => (z,v)))
      exact w.comp (by fun_prop)
    have k : HasCompactSupport (Tritium.tensor a h z) := HasCompactSupport.intro kh.isCompact
      (fun y hy => by rw [Tritium.tensor,image_eq_zero_of_notMem_tsupport hy,mul_zero])
    have c : Continuous (Tritium.tensor a h z) := continuous_const.mul ch
    have m : Integrable (fun v => F (z,1,v) * Tritium.tensor a h z v) :=
      (cs.mul c).integrable_of_hasCompactSupport (HasCompactSupport.intro k.isCompact
        (fun y hy => by rw [Pi.mul_apply,image_eq_zero_of_notMem_tsupport hy,mul_zero]))
    have e : (∫ v : Space, F (z,1,v)*Tritium.tensor a h z v) = 0 :=
      orbit_integral (h:=Tritium.tensor a h z) dc t z (by intro v; rw [Tritium.tensor,Tritium.tensor,n,mul_neg])
    unfold Relaxation.sample
    rw [← sub_zero (∫ v, r.cells t z (1,v)*Tritium.tensor a h z v),← e,← integral_sub
      (sample_finite _ k c _ _) m]
    refine slice_le (by positivity) o ?_ ?_
    · filter_upwards with v hv
      rw [Tritium.tensor,u _ hv,mul_zero,mul_zero,mul_zero,sub_self]
    filter_upwards [g] with v hv
    change r.cells t z (1,v) = F (z,1,v) + t * H (z,1,v) at hv
    rw [← sub_mul,hv,add_sub_cancel_left,Tritium.tensor,norm_mul,norm_mul,norm_mul,
      Real.norm_of_nonneg pt.le]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (b₁ z) (b₂ v) (norm_nonneg _) p₀)
      (mul_nonneg pt.le (norm_nonneg _))).trans ?_
    change t * ‖H (z,1,v)‖ * (C*R) ≤ C*R*t * (‖H (z,1,v)‖ * (1+‖(0:MaxwellGroup.State) z‖))
    rw [← mul_assoc (C*R*t),show C*R*t*‖H (z,1,v)‖ = t * ‖H (z,1,v)‖ * (C*R) by ring]
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (norm_nonneg _))
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left j (by positivity)).trans_eq (by ring)

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
