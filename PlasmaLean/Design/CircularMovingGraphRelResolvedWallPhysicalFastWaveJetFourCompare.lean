/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFourField

/-! # Field and profile transfer on the four-rate interval -/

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
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open LaunchStress Mollifier.Residual

open Onset.Sensor Onset.Skew
variable {δ σ κ : ℝ} {h g : ℝ → ℝ} (D : Set Space) (e : Space)

open Onset.Relaxation

/-- Only the fuel and fast-helium exposures must vanish, even when
taking limits through genuinely different physical pulses. -/
theorem joint_four {ι : Type*} {f : Filter ι} {A : ι → Fin 6 → ℝ} {R T : ι → ℝ}
    {p q : ℝ} (r₀ : Physical d L hi a K₀) (m : b.Q ≤ L)
    (r : ∀ i, Physical d L hi (A i) (R i)) (h : ∀ i j, 0 ≤ A i j)
    (pos : ∀ᶠ i in f, 0 < T i)
    (small : Tendsto (fun i => four (A i) * T i) f (𝓝 0))
    (u : Tendsto (fun i => A i 0) f (𝓝 p))
    (v₁ : Tendsto (fun i => A i 2) f (𝓝 q)) :
    Tendsto (fun i => (T i^2)⁻¹ • (actual (r i) (T i) - field v d.width d.length))
      f (𝓝 (jet r₀ p q)) := by
  have j : Tendsto (fun i => jet (r i) (A i 0) (A i 2)) f (𝓝 (jet r₀ p q)) := by
    have z : Tendsto (fun i => jet r₀ (A i 0) (A i 2)) f (𝓝 (jet r₀ p q)) :=
      ((((u.smul tendsto_const_nhds).add
        (v₁.smul tendsto_const_nhds)).add_const _).const_smul _)
    exact z.congr' <| Eventually.of_forall fun i => by dsimp only; rw [intrinsic r₀ (r i)]
  have e : Tendsto (fun i => jetError (r i) (T i)) f (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ l
    let P := |1+p+q| + 1
    have a : 0 < P := by unfold P; positivity
    have b := ((u.const_add 1).add v₁).eventually
      (gt_mem_nhds (show 1+p+q < P from (le_abs_self _).trans_lt (lt_add_one _)))
    obtain ⟨c,g,k⟩ := approximation_four r₀ m (div_pos l a)
    filter_upwards [pos,small.eventually (gt_mem_nhds g.1),b] with i hi ht y
    rw [dist_zero_right]
    exact (k _ (h i) (r i) _ hi ht.le).trans_lt
      ((mul_lt_mul_of_pos_left y (div_pos l a)).trans_eq (div_mul_cancel₀ _ a.ne'))
  simpa only [jetError,sub_add_cancel,zero_add] using e.add j

/-- The same angular secant estimate applies on the four-rate clock
since only the deuterium and electron components enter the profile. -/
theorem Precise.compact {D : Set Space} (h : Precise d D η C) (p : 0 ≤ η)
    (q : 0 < t) (s : ∀ i, 0 ≤ α i) (k : four α*t ≤ C) (e : Space) :
    ‖Sensor.probe D e (Relaxation.secant d.profile.data (α 0) (α 2) t -
      Relaxation.tangent d.profile.data (α 0) (α 2))‖ ≤
      η * (2 * ‖Sensor.probe D e (Relaxation.tangent d.profile.data (α 0) (α 2))‖) := by
  let β := fun i : Fin 6 => if i = 0 ∨ i = 2 then α i else 0
  have u : ∀ i, 0 ≤ β i := fun i => by unfold β; split; exact s _; exact le_rfl
  have z : Angular.six β ≤ four α := by
    apply max_le
    · exact le_max_left ..
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans (four_one s))).mpr
    intro i
    rw [Real.norm_of_nonneg (u i)]
    unfold β
    split
    next i => rcases i with rfl|rfl <;> exact four_slot s (by norm_num) (by norm_num)
    exact zero_le_one.trans (four_one s)
  exact h.angular p q u ((mul_le_mul_of_nonneg_right z q.le).trans k) e

theorem comparison_four (r₀ : Physical d L hi a K₀) (r : Physical d L hi α K)
    (p : 0 ≤ η) (q : 0 < t) (s : ∀ i, 0 ≤ α i)
    (j : ‖(t^2)⁻¹ • regular r t - jet r₀ 0 0‖ ≤ η)
    (n : ‖e‖ = 1) (h : Precise d D η C) (k : four α*t ≤ C) :
    let P := Sensor.probe D e
    let U := coefficient r₀ (α 0) (α 2)
    |‖P (signature r t)‖ - ‖P U‖| ≤ 2*η*(1+‖baseline r₀‖+‖P U‖) := by
  intro P U
  let T := Relaxation.tangent d.profile.data (α 0) (α 2)
  let W := Relaxation.secant d.profile.data (α 0) (α 2) t
  have a := h.compact p q s k e
  have b := P.le_of_opNorm_le (probe_cap D n)
    ((t^2)⁻¹ • regular r t - jet r₀ 0 0)
  rw [one_mul] at b
  have m := b.trans j
  rw [driven r q] at m
  have v : ‖P (divided r t - jet r₀ (α 0) (α 2))‖ ≤ η + η*(2*‖P T‖) := by
    have z : divided r t - jet r₀ (α 0) (α 2) =
        divided r t - W - jet r₀ 0 0 + (W - T) := by
      unfold T
      rw [tangent_jet r₀]
      abel
    rw [z,map_add]
    exact (norm_add_le ..).trans (add_le_add m a)
  have z : 2*‖P T‖ ≤ ‖baseline r₀‖ + ‖P U‖ := by
    rw [show T = _ from tangent_jet r₀ (α 0) (α 2),map_sub]
    apply (mul_le_mul_of_nonneg_left (norm_sub_le ..) (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [mul_add,probe_jet,probe_jet,add_comm]
    simp only [coefficient,zero_smul,zero_add,U]
    exact add_le_add_left ((P.le_of_opNorm_le (probe_cap D n) _).trans (by rw [one_mul])) _
  refine (abs_norm_sub_norm_le ..).trans ?_
  rw [show P (signature r t) = P (normalizedChange r t) from probe_project D e _,
    show normalizedChange r t = (-2:ℝ) • divided r t from rfl]
  nth_rw 1 [show P U = (-2:ℝ) • P (jet r₀ (α 0) (α 2)) from by
      rw [← map_smul,jet,smul_inv_smul₀ (by norm_num : (-2:ℝ) ≠ 0)] ]
  rw [map_smul,← smul_sub,← map_sub,norm_smul,show ‖(-2:ℝ)‖ = 2 by norm_num]
  exact (mul_le_mul_of_nonneg_left (v.trans
    (add_le_add_right (mul_le_mul_of_nonneg_left z p) _)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
