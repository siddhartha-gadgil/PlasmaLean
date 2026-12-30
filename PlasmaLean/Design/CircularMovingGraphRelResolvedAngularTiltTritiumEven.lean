/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumTotal

/-! # Tritium has no dipole on the exact angular orbit -/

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

variable {σ : ℝ}

theorem orbit_even (_d : BalancedPulse b W S w Λ L F hi rate)
    (t : ℝ) (z p : Space) :
    Angular.angular x (chargeUnit ε) (J.state w Λ (S (w/Λ))) rate t (z,1,-p) =
      Angular.angular x (chargeUnit ε) (J.state w Λ (S (w/Λ))) rate t (z,1,p) := by
  simp only [angular_formula,norm_neg,piece_sign,
    dipole_rest _ _ _ _ _ (by decide : (1:Fin 6) ≠ 0) (by decide),mul_zero,
    Angular.parity,one_mul]

theorem orbit_odd (d : BalancedPulse b W S w Λ L F hi rate)
    (t : ℝ) (z E : Space) :
    (∫ p : Space, Angular.angular x (chargeUnit ε) (J.state w Λ (S (w/Λ))) rate t (z,1,p) *
      ⟪Average.V (masses 1) p,E⟫) = 0 := by
  let f := fun p => Angular.angular x (chargeUnit ε) (J.state w Λ (S (w/Λ))) rate t (z,1,p) *
    ⟪Average.V (masses 1) p,E⟫
  have h : (fun p => f (-p)) = fun p => -f p := by
    funext p
    have e : Average.V (masses 1) (-p) = -Average.V (masses 1) p := by
      simp [Average.V,Rel.Collision.H]
    simp only [f,orbit_even d,e,inner_neg_left,mul_neg]
  have j := congrArg (fun g => ∫ y : Space, g y) h
  change (∫ y, f (-y)) = ∫ y, -f y at j
  rw [integral_neg_eq_self,integral_neg] at j
  change (∫ y, f y) = 0
  linarith

theorem orbit_read (d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3))
    (ha : MemLp a 2 volume) (p : ∀ i, 0 ≤ α i) (ht : 0 < t) (E : Space) :
    reader a E (toCurrent (chargeUnit ε) L (screen 1 (Angular.angular x (chargeUnit ε)
      (J.state w Λ (S (w/Λ))) (fun i z => α i/z^3) t))) = 0 := by
  obtain ⟨_,_,h⟩ := piece_ball d.profile.data
  rw [reader_screen ha E _ _ (angular_test d.profile.data p ht).mem]
  · simp only [orbit_odd d,mul_zero,integral_zero]
  filter_upwards with y j
  rcases y with ⟨z,i,m⟩
  have u (k : Mode) : piece x (chargeUnit ε) (J.state w Λ (S (w/Λ))) k i z m = 0 := by
    by_contra e
    exact j ⟨trivial,mem_closedBall_zero_iff.mpr ((h k i z m e).2.trans (margin d))⟩
  simp only [angular_formula,u,zero_add,mul_zero]

theorem current_smul (m : MemLp H 2 Species.ν) (q L u : ℝ) :
    toCurrent q L (u • H) = u • toCurrent q L H := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul u (toCurrent q L H),toCurrent_eq q L (m.const_smul u),
    toCurrent_eq q L m] with z k h g
  rw [h,k,Pi.smul_apply,g,currentPart,currentPart,← integral_smul]
  exact integral_congr_ae (ae_of_all _ fun _ => (smul_smul u _ _).symm)

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
