/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceArea

/-! # Localization of the current in the last positive gas layer -/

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
variable {O : Set Space} {p n z : Space} {R r : ℝ}

theorem axial_square (p z : Space) (n₁ : ‖n‖ = 1) (t : ℝ) :
    dist z (p+t • n)^2 = ‖z-p‖^2 - 2*t*⟪z-p,n⟫+t^2 := by
  rw [dist_eq_norm,← sub_sub,norm_sub_sq_real,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,n₁]
  ring

theorem near_contact (pr : 0 < r) (m : r < R)
    (n₁ : ‖n‖ = 1) (e : ball (p + R • n) R ⊆ Oᶜ)
    (h : z ∈ closure O) (s : t ∈ Ioc 0 r) (v : z ∈ ball (p + t • n) r) :
    (R-r)*dist z p^2 < R*(r^2-t^2) := by
  have a : R ≤ dist z (p + R • n) := by
    have b : O ⊆ (ball (p + R • n) R)ᶜ := fun _ b i => e i b
    exact le_of_not_gt fun l => (closure_minimal b isOpen_ball.isClosed_compl h) (mem_ball.mpr l)
  have i : R^2 ≤ dist z (p + R • n)^2 := pow_le_pow_left₀ (pr.trans m).le a _
  have j : dist z (p + t • n)^2 < r^2 :=
    pow_lt_pow_left₀ (mem_ball.mp v) dist_nonneg (by norm_num)
  rw [axial_square _ _ n₁] at i j
  rw [dist_eq_norm]
  have l := mul_le_mul_of_nonneg_right s.2 (sq_nonneg ‖z-p‖)
  linarith only [l,mul_le_mul_of_nonneg_left i s.1.le,mul_lt_mul_of_pos_left j (pr.trans m)]

/-- Each arbitrarily small positive band has a point whose entire
contributing part of the source lies in the prescribed neighbourhood
of this particular frontier point. -/
theorem last_contact (o : Rolling O R) (pr : 0 < r) (m : r < R)
    (q : p ∈ frontier O) (b : 0 < δ) {V : Set Space} (v : V ∈ 𝓝 p) :
    ∃ x, fraction r O x ∈ Ioo 0 δ ∧ p ∈ ball x r ∧ ball x r ∩ closure O ⊆ V := by
  obtain ⟨n,n₁,_,e⟩ := o.normal p q
  obtain ⟨u,i,w⟩ := Metric.mem_nhds_iff.mp v
  have a : Continuous (fun t : ℝ => fraction r O (p+t • n)) :=
    (smooth_fraction o.bounded pr).continuous.comp (by fun_prop)
  have g : Continuous (fun t : ℝ => R*(r^2-t^2)) := by fun_prop
  have h : R*(r^2-r^2) < (R-r)*u^2 := by
    rw [sub_self,mul_zero]
    exact mul_pos (sub_pos.mpr m) (pow_pos i _)
  have f : fraction r O (p+r • n) < δ := (zero_ray o n₁ e pr m.le).trans_lt b
  have t₁ : ∀ᶠ t in 𝓝[<] r, t ∈ Ioo 0 r := Ioo_mem_nhdsLT pr
  have t₂ : ∀ᶠ t in 𝓝[<] r, fraction r O (p+t • n) < δ :=
    (a.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds f)
  have t₃ : ∀ᶠ t in 𝓝[<] r, R*(r^2-t^2) < (R-r)*u^2 :=
    (g.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds h)
  obtain ⟨t,j,k,y⟩ := (t₁.and (t₂.and t₃)).exists
  have z : p ∈ ball (p+t • n) r := by
    rw [mem_ball,dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg j.1.le,n₁,mul_one]
    exact j.2
  refine ⟨p+t • n,⟨?_,k⟩,z,?_⟩
  · apply (Mollifier.support o pr m.le).mp
    obtain ⟨x,a,c⟩ := mem_closure_iff.mp (frontier_subset_closure q) _ isOpen_ball z
    exact mem_thickening_iff.mpr ⟨x,c,(dist_comm _ _).trans_lt a⟩
  intro z l
  apply w
  apply mem_ball.mpr
  have u' := near_contact pr m n₁ e l.2 ⟨j.1,j.2.le⟩ l.1
  exact lt_of_pow_lt_pow_left₀ 2 i.le (lt_of_mul_lt_mul_left
    (u'.trans y) (sub_nonneg.mpr m.le))

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
