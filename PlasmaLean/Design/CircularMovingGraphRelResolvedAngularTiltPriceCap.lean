/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceTorus

/-! # A periodic maximum test localized on a support cap -/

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


namespace Sensor
open Real
variable {f g : Plane → ℝ} {a : ℝ}

theorem reduce_pair (i : Periodic f) (j : Periodic g) (p : Plane) :
    ∃ q ∈ angularCell, f q = f p ∧ g q = g p := by
  obtain ⟨x,t⟩ := p
  obtain ⟨n,h,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x 0
  obtain ⟨k,m,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos t 0
  rw [zero_add] at h m
  refine ⟨(x-n • (2*π),t-k • (2*π)),⟨Ico_subset_Icc_self h,Ico_subset_Icc_self m⟩,?_⟩
  have b (w : Plane → ℝ) (h : Periodic w) :
      w (x-n • (2*π),t-k • (2*π)) = w (x,t) := by
    have h₁ : Function.Periodic (fun z => w (z,t-k • (2*π))) (2*π) :=
      fun z => h.first _ _
    have h₂ : Function.Periodic (fun z => w (x,z)) (2*π) :=
      fun z => h.second _ _
    exact (h₁.sub_zsmul_eq (x:=x) n).trans (h₂.sub_zsmul_eq (x:=t) k)
  exact ⟨b _ i,b _ j⟩

/-- Maximizing the positive multiple of exp(g) cuts away the branch
of the primitive outside the cap. Along every height-preserving
direction at that maximum the primitive has zero derivative. -/
theorem cap_critical (i : Periodic f) (j : Periodic g) (d : Differentiable ℝ f)
    (h : ∀ p, a < f p → DifferentiableAt ℝ g p)
    (p : Plane) (l : a < f p) :
    ∃ q, a < f q ∧ ∀ v, fderiv ℝ f q v = 0 → fderiv ℝ g q v = 0 := by
  obtain ⟨b,m,n⟩ := exists_between l
  let K := angularCell ∩ {q | b ≤ f q}
  let F (q : Plane) := (f q - b) * Real.exp (g q)
  have k : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const d.continuous)
  have u : ContinuousOn g K := fun q i =>
    (h q (m.trans_le i.2)).continuousAt.continuousWithinAt
  have c : ContinuousOn F K := (d.continuous.continuousOn.sub continuousOn_const).mul (Real.continuous_exp.comp_continuousOn u)
  obtain ⟨w,t,y,_⟩ := reduce_pair i j p
  have l : b < f w := n.trans_eq y.symm
  have r : w ∈ K := ⟨t,l.le⟩
  obtain ⟨q,o,z⟩ := k.exists_isMaxOn ⟨w,r⟩ c
  have a₀ : 0 < F q := (mul_pos (sub_pos.mpr l) (Real.exp_pos _)).trans_le (z r)
  have b₀ : b < f q := sub_pos.mp (pos_of_mul_pos_left a₀ (Real.exp_pos _).le)
  have y : IsLocalMax F q := by
    filter_upwards [d.continuous.continuousAt.preimage_mem_nhds (lt_mem_nhds b₀)] with v v₁
    obtain ⟨w,u,a,c⟩ := reduce_pair i j v
    have e : w ∈ K := ⟨u,(show b < f v from v₁).le.trans_eq a.symm⟩
    have l : F w = F v := by unfold F; rw [a,c]
    exact l.symm.trans_le (z e)
  refine ⟨q,m.trans b₀,?_⟩
  intro v s
  have df := ((d q).hasFDerivAt.sub_const b).mul
    (h q (m.trans b₀)).hasFDerivAt.exp
  have dx := DFunLike.congr_fun (df.fderiv.symm.trans y.fderiv_eq_zero) v
  simp only [add_apply,smul_apply,smul_eq_mul,zero_apply,s] at dx
  apply (mul_eq_zero.mp (show F q * fderiv ℝ g q v = 0 by
    unfold F
    linarith only [dx])).resolve_left a₀.ne'

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
