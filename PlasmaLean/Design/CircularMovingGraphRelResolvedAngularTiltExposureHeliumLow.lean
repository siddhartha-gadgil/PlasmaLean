/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTailDrive
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularDipole

/-! # The low-energy alpha sector forces aligned incident momenta -/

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

/-- Lab kinetic energy of a helium-4 nucleus in keV. -/
def kinetic (p : Space) := Collision.H Collision.A p - Collision.A

theorem kinetic_continuous : Continuous kinetic := by
  unfold kinetic Collision.H
  fun_prop

theorem alpha_incident (i : Incident) (o : Direction) :
    Local.alpha (i.pD,i.pT) o = i.alpha o := by
  simp only [Local.alpha,Incident.alpha,Incident.w,Incident.frame,Collision.labFrame,
    Collision.Frame.fromLab,Incident.W,Incident.P,i.lab_eq]

private theorem incident_small (i : Incident) (h : ⟪i.pD,i.pT⟫ ≤ 0) : ‖i.P‖ ≤ 44000 := by
  have a : ‖i.pD‖^2 ≤ 400*Collision.D := by
    rw [Incident.pD,norm_smul,Real.norm_of_nonneg Collision.positive.1.le,mul_pow]
    have u := i.deuterium
    unfold Collision.x at u
    linarith only [mul_le_mul_of_nonneg_left u Collision.positive.1.le]
  have b : ‖i.pT‖^2 ≤ 400*Collision.T := by
    rw [Incident.pT,norm_smul,Real.norm_of_nonneg Collision.positive.2.1.le,mul_pow]
    have u := i.tritium
    unfold Collision.x at u
    linarith only [mul_le_mul_of_nonneg_left u Collision.positive.2.1.le]
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 44000)).mp
  rw [Incident.P,norm_add_sq_real]
  have m := Collision.masses.2.2.1.2
  unfold Collision.M at m
  linarith only [a,b,h,m]

private theorem shift_lt (h : i.Accepted) (m : i.alphaK o < 2000) :
    ⟪i.P,i.w o⟫ < -1560 * i.W := by
  have l : 3560 ≤ i.alphaMean := by
    exact le_add_of_le_of_nonneg (i.center_window h).1.le
      (mul_nonneg (by linarith only [(i.alpha_share h).1]) i.center.2.2.1)
  rw [i.alpha_formula h (show ‖(o : Space)‖ = 1 from mem_sphere_zero_iff_norm.mp o.property),
    div_mul_eq_mul_div] at m
  rw [Incident.w,real_inner_smul_right]
  exact (div_lt_iff₀ i.W_pos).mp (by linarith only [l,m])

theorem incident_low (h : i.Accepted) (m : i.alphaK o < 2000) :
    0 < ⟪i.pD,i.pT⟫ ∧ ⟪i.alpha o,i.P⟫ < 0 := by
  have n := shift_lt h m
  have v := Collision.masses.2.2.1.1.trans_le i.W_lower
  constructor
  · by_contra! a
    have b := (le_abs_self ⟪i.P,-(i.w o)⟫).trans (abs_real_inner_le_norm _ _)
    rw [inner_neg_right,norm_neg,
      i.w_norm (show ‖(o : Space)‖ = 1 from mem_sphere_zero_iff_norm.mp o.property)] at b
    linarith only [n,b,v,mul_le_mul (incident_small i a) (i.center_momentum h).2.le
      (i.center_momentum h).1.le (by norm_num)]
  have q : i.frame.shift (i.w o) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by change ⟪i.P,i.w o⟫ ≤ 0; linarith only [n,v])
      (add_nonneg i.frame.lab_pos.le i.frame.center_pos.le)
  have c : i.frame.coeff (Collision.h i.W) (i.w o) ≤ 1 := by
    apply le_trans (div_le_div_of_nonneg_right (add_le_of_nonpos_right q) i.W_pos.le)
    linarith only [(i.alpha_share h).2]
  rw [Incident.alpha,Collision.Frame.momentum,inner_add_left,real_inner_smul_left,
    real_inner_comm i.P (i.w o)]
  change ⟪i.P,i.w o⟫ + _ * ⟪i.P,i.P⟫ < 0
  rw [real_inner_self_eq_norm_sq]
  linarith only [n,v,mul_le_mul_of_nonneg_right c (sq_nonneg ‖i.P‖),
    pow_le_pow_left₀ (norm_nonneg _) i.momentum_cap.le 2]

theorem low {p q : Space} (h : accepted c (p,q) ≠ 0)
    (m : kinetic (Local.alpha (p,q) o) < 2000) :
    0 < ⟪p,q⟫ ∧ ⟪Local.alpha (p,q) o,p+q⟫ < 0 := by
  obtain ⟨v,u,e⟩ := accepted_incident h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rw [alpha_incident] at m ⊢
  exact incident_low u m

end Helium
end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
