/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumUpdate

/-! # The weak Lorentz force as a spatially weighted probe -/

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

def kernel (q : ℝ) (i : Fin 6) (a h : Space → ℝ) (D : Space → Space) (A : MaxwellGroup.State)
    (z : Space) := term q i a h z (Transport.pair A D z)

theorem force_probe (q : ℝ) (i : Fin 6) {D : Space → Space} (m : Continuous D)
    (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    (ch : ContDiff ℝ 2 h) (kh : HasCompactSupport h) :
    ∃ C ≥ (0:ℝ), ∀ A : MaxwellGroup.State,
      LocalProbe (kernel q i a h D A) (tsupport a) L A C := by
  obtain ⟨B,p,k⟩ := probes ca ka
  obtain ⟨R,r,v,d⟩ := twice_probes ch kh
  have u : IsCompact (tsupport a) := ka
  obtain ⟨M,w⟩ := u.exists_bound_of_continuousOn m.continuousOn
  have n := Relaxation.price_nonneg q i (abs_nonneg M)
  have c : 0 ≤ B*R*(Relaxation.price q |M| i + 1) := by positivity
  obtain ⟨_,j⟩ := regular_two i ca ka ch kh
  let f := fun y : Space × Values × Species.Momentum =>
    Transport.streaming masses (charges q) (trial i a h) 0 y.1 y.2.1 y.2.2
  have hf : Continuous f := streaming_joint masses_pos (charges q)
    (fun j' => (j j').of_le (by norm_num)) _
  have eq (z : Space) (X : Values) (p : Space) :
      f (z,X,i,p) = term q i a h z X p := by
    unfold f
    rw [stream_two ca ch (by simp)]
    simp only [place,ite_true]
  refine ⟨_,c,?_⟩
  intro A
  refine ⟨?_,?_,?_,c,?_⟩
  · have eq' : Function.uncurry (kernel q i a h D A) =
        f ∘ fun y : Space × Space => (y.1,Transport.pair A D y.1,i,y.2) :=
      funext fun _ => (eq ..).symm
    rw [eq']
    exact hf.measurable.comp (measurable_fst.prodMk
      (((pair_meas A m.measurable).comp measurable_fst).prodMk
        (measurable_const.prodMk measurable_snd)))
  · intro z
    have eq' : kernel q i a h D A z = f ∘ fun p => (z,Transport.pair A D z,i,p) :=
      funext fun p => (eq ..).symm
    rw [eq']
    exact hf.comp (by fun_prop)
  · intro z
    exact HasCompactSupport.intro kh.isCompact (fun p hp => term_large _ _ _ _ _ hp)
  intro z hz p' _
  exact term_two k v d p r q i z p' ((w _ hz).trans (le_abs_self _))

theorem accel_diff (q : ℝ) (i : Fin 6) (v d : Space) (X Y : Fiber) :
    ‖accel q i v (X,d) - accel q i v (Y,d)‖ ≤ Relaxation.price q 0 i * ‖X-Y‖ := by
  simp only [accel,← smul_sub,add_sub_add_comm,← Fields.cross_sub_right,
    sub_self,add_zero,← map_sub]
  rw [norm_smul]
  unfold Relaxation.price
  rw [add_zero,mul_assoc,add_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_add_le ..).trans (add_le_add (readE.le_opNorm _) ?_)
  exact (norm_cross_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (V_bound (masses_pos i) v)).trans (readB.le_opNorm _))

theorem kernel_diff (q : ℝ) (i : Fin 6) (D : Space → Space)
    (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    (ch : ContDiff ℝ 2 h) (kh : HasCompactSupport h) :
    ∃ C ≥ (0:ℝ), ∀ A B : MaxwellGroup.State, ∀ z p,
      ‖kernel q i a h D A z p - kernel q i a h D B z p‖ ≤ C*‖A z - B z‖ := by
  obtain ⟨X,k,x⟩ := probes ca ka
  obtain ⟨Y,j,_,y⟩ := twice_probes ch kh
  have m := Relaxation.price_nonneg q i (le_refl 0)
  refine ⟨X*(Y*(Relaxation.price q 0 i)),by positivity,?_⟩
  intro A B z p
  unfold kernel Relaxation.term
  rw [add_sub_add_right_eq_sub,← mul_sub,← map_sub,norm_mul,mul_assoc,mul_assoc]
  refine mul_le_mul (x.value z) (((fderiv ℝ h p).le_opNorm _).trans ?_) (norm_nonneg _) k
  exact mul_le_mul (y _) (accel_diff q i p (D z) (A z) (B z)) (norm_nonneg _) j

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
