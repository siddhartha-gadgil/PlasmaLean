/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRadialDatum

/-! # Uniform approximation from a finite family of exact cells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular


open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction (Parameters)
open Pulse.Exterior

variable {s : Finset Space} {U E : Set Space} {d : ℝ} {g : Space → Space → ℝ}
    {a : Preparation} {sensor : Sensors} {P : Parameters} {T L : ℝ}
    {Y : Space → Pulse.Exterior.Profile} {V : Space → ℝ → Cell}

variable {Z : Phase → ℝ} {R B A : ℝ}

theorem Patches.truncated (h : Patches s U d E g)
    (r : ∀ j, ReferenceCell a sensor P T L (Y j) (V j))
    (l : ∀ z i t, t ∈ Icc 0 T → ∀ p, L < ‖p‖ → Y z i (t,p) = 0) :
    ∀ t ∈ Icc 0 T, Truncated L ((h.trial r).test.density t) := by
  intro t ht
  filter_upwards [(h.trial r).test.density_ae t] with z q j
  rw [q,eval,mix_apply]
  have p : L < ‖z.2.2‖ := lt_of_not_ge (fun v => j (mem_closedBall_zero_iff.mpr v))
  exact Finset.sum_eq_zero fun i _ => by rw [l i z.2.1 t ht z.2.2 p,mul_zero]

open Rel.Transfer.Sensors (shift)
open Discrepancy.Exterior (Lift)

/-- Approximate the collection of independently chosen cell evolutions.
First fix the centers by the modulus of the initial data. The resulting
finite list has bounded time derivatives, so the exceptionally small
spatial set can then absorb both the state and the time-slope errors. -/
theorem Datum.approximate (f : Datum Z (ball 0 A) R B)
    (r : ∀ j, ReferenceCell a sensor P T L (Y j) (V j))
    (i : ∀ z y, value (Y z) 0 y = Z (z,y))
    (l : ∀ z i t, t ∈ Icc 0 T → ∀ p, L < ‖p‖ → Y z i (t,p) = 0)
    (q : Fin 6 → ℝ) (N Q : ℝ) {η : ℝ} (p : 0 < η) :
    Approx (combined P (sensor.theta a.p) (sensor.gain a.p P)) q T
      (P.loss+shift P) P.A N Q L Z η := by
  obtain ⟨K,k,c⟩ := Angular.cost (q:=q) (T:=T) (ρ:=P.loss+shift P) (M:=P.A) (N:=N)
    (P:=Q) (Lift.physical L sensor a.p P)
  let U := ball (0:Space) A
  obtain ⟨u,b,w⟩ := small_amplitude (volume.real U * mass R) (half_pos p)
  obtain ⟨d,j,near⟩ := f.near u b
  obtain ⟨t,e⟩ := (isCompact_closedBall (0:Space) A).elim_finite_subcover
    (fun x => ball x d) (fun _ => isOpen_ball) (fun z _ => mem_iUnion.mpr ⟨z,mem_ball_self j⟩)
  have w₀ (z : Space) (n : z ∈ U) : ∃ i ∈ t, z ∈ ball i d :=
    by
      obtain ⟨i,m,o⟩ := mem_iUnion₂.mp (e (ball_subset_closedBall n))
      exact ⟨i,m,o⟩
  obtain ⟨H,v,m⟩ := ((eventually_ge_atTop (0:ℝ)).and (controls t r)).exists
  let ξ := η/(K+1)
  have x : 0 < ξ := by unfold ξ; positivity
  obtain ⟨δ,b₁,b₂⟩ := small_area R (B+B) (half_pos p)
  obtain ⟨ε,j₁,j₂⟩ := small_area H H x
  obtain ⟨E,me,n,e,g,h⟩ := patches t d (show IsOpen U from isOpen_ball) (lt_min b₁ j₁)
  have tr := h.truncated r l
  refine ⟨_,h.trial r,h.initial r w₀ f i near p.le me n measurableSet_ball
    measure_ball_lt_top.ne w (b₂ E (e.trans (min_le_left ..))),tr,?_⟩
  intro a' t ht
  obtain ⟨q₁,q₂⟩ := Band.exceptions (h.trial r) (h.band r v m) t me n x.le
    (j₂ E (e.trans (min_le_right ..)))
  exact (residual a' c k (h.trial r) (tr t (Ioo_subset_Icc_self ht)) me
    (h.matches r w₀ ht (a'.zero t)) q₁ q₂).mono
      (mul_div_cancel₀ η (show K+1 ≠ 0 by positivity)).le

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
