/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPerformanceTen
public import PlasmaLean.Design.CircularMovingGraphRelResolvedCurl
public import PlasmaLean.Design.CircularMovingGraphRelGlobalEnergyCross

/-! # Stationary Maxwell response to an exact launch current -/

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

/-- A C¹ magnetic field and its curl lie in the energy space. Cutting
off both outside a backward cone gives the constant forced trajectory
there, without requiring compact support of the magnetic field. -/
theorem local_hold {B₀ : Space → Space} (c : ContDiff ℝ 1 B₀)
    (e : ∀ᵐ x, A x = MaxwellGroup.magnetic (B₀ x))
    (j : ∀ᵐ x, V x = injection (fieldCurl B₀ x))
    (ht : 0 ≤ t) (R : ℝ) :
    localization 0 R (forced A (fun _ => -V) t - A) = 0 := by
  obtain ⟨G,d,k,h⟩ := CurvedFace.cut_regular (isCompact_closedBall (0:Space) (R+t))
    isOpen_univ (subset_univ _) (by norm_num) c.contDiffOn
  let g := MaxwellGroup.magnetic ∘ G
  have cg : ContDiff ℝ 1 g := MaxwellGroup.magnetic.contDiff.comp d
  have kg : HasCompactSupport g := k.comp_left (map_zero MaxwellGroup.magnetic)
  have m : MemLp g 2 volume := cg.continuous.memLp_of_hasCompactSupport kg
  have b := curl_reg cg kg
  have n : MemLp (curlFull g) 2 volume :=
    (((b 0).1.add (b 1).1).add (b 2).1).memLp_of_hasCompactSupport
      (((b 0).2.add (b 1).2).add (b 2).2)
  have p := classical_graph cg kg m.coeFn_toLp n.coeFn_toLp
  have a (l : ℝ) (hl : l ≤ R+t) :
      localization 0 l (A - m.toLp _) = 0 := by
    apply local_eq
    filter_upwards [e,m.coeFn_toLp] with x z y r
    rw [z,y]
    exact congrArg MaxwellGroup.magnetic
      (h x (ball_subset_closedBall (ball_subset_ball hl r))).self_of_nhds.symm
  have q : localization 0 (R+t) (V - n.toLp _) = 0 := by
    apply local_eq
    filter_upwards [j,n.coeFn_toLp] with x z y r
    rw [z,y,MaxwellGroup.curl_mag x (d.differentiable one_ne_zero x),
      fieldCurl,fieldCurl,(h x (ball_subset_closedBall r)).fderiv_eq]
  have diff := local_stability (u:=A) (v:=m.toLp g) 0 R
    (show t ∈ Icc (0:ℝ) t from ⟨ht,le_rfl⟩)
    (g:=fun _ => -V) (j:=fun _ => -n.toLp _)
    intervalIntegrable_const intervalIntegrable_const
  simp only [static_force p,← neg_sub',map_neg,q,a _ le_rfl,norm_zero,neg_zero,
    intervalIntegral.integral_zero,add_zero] at diff
  have w := norm_le_zero_iff.mp diff
  have v := a R (by linarith)
  rw [map_sub,sub_eq_zero] at v w
  rw [map_sub,w,v,sub_self]

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
