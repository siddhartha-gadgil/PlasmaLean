/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationCompare

/-! # The accumulated response increases strictly and its ratio to exposure decreases -/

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


variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {i : Fin 6}

namespace Relaxation

variable (d : BalancedPulse b W S w Λ L F hi rate)

theorem share_forward (r : i = 0 ∨ i = 2) :
    Forward (current₀ d) (share d.profile.data i) :=
  radial_forward d r (fun _ _ => one_pos) (full_mem d.profile.data i)

theorem response_increase (r : i = 0 ∨ i = 2) (p : 0 ≤ s) (q : s < t) :
    Forward (current₀ d) (response d.profile.data i t - response d.profile.data i s) := by
  have g := radial_compare d r (lost_mem d.profile.data i (p.trans q.le))
    (lost_mem d.profile.data i p) (s:=1) (t:=1) (fun y u => by simpa using lost_strict q u)
  simp only [one_smul] at g
  exact g

theorem response_gap (r : i = 0 ∨ i = 2) (p : 0 ≤ s) :
    Forward (current₀ d) (share d.profile.data i - response d.profile.data i s) := by
  have g := radial_compare d r (full_mem d.profile.data i) (lost_mem d.profile.data i p)
    (s:=1) (t:=1) (fun y _ => by simpa using lost_gap s y)
  simp only [one_smul] at g
  exact g

theorem response_ratio (r : i = 0 ∨ i = 2) {z : ℝ} (j : 0 < z) (p : 0 < s) (q : s < t) :
    Forward (current₀ d) (s⁻¹ • response d.profile.data i (s*z) -
      t⁻¹ • response d.profile.data i (t*z)) :=
  radial_compare d r (lost_mem d.profile.data i (mul_pos p j).le)
    (lost_mem d.profile.data i (mul_pos (p.trans q) j).le)
    (fun _ v => lost_ratio j v p q)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H}

theorem average_increase (h : Visible (current₀ d) P) (r : i = 0 ∨ i = 2)
    (p : 0 ≤ s) (q : s < t) :
    Bright (current₀ d) P (average d.profile.data i t - average d.profile.data i s) := by
  have j := interval d.profile.data i p zero_le_one
  have k := interval d.profile.data i (p.trans q.le) zero_le_one
  rw [average,average,← intervalIntegral.integral_sub k j]
  apply bright_average (k.sub j)
  intro z v
  exact h.bright (response_increase d r (mul_nonneg p v.1.le) (mul_lt_mul_of_pos_right q v.1))

theorem average_gap (h : Visible (current₀ d) P) (r : i = 0 ∨ i = 2) (p : 0 ≤ s) :
    Bright (current₀ d) P (share d.profile.data i - average d.profile.data i s) := by
  have j := interval d.profile.data i p zero_le_one
  have e : (∫ _ in (0:ℝ)..1, share d.profile.data i) = share d.profile.data i := by simp
  rw [← e,average,← intervalIntegral.integral_sub intervalIntegrable_const j]
  apply bright_average (intervalIntegrable_const.sub j)
  intro z v
  exact h.bright (response_gap d r (mul_nonneg p v.1.le))

theorem average_ratio (h : Visible (current₀ d) P) (r : i = 0 ∨ i = 2)
    {z : ℝ} (j : 0 < z) (p : 0 < s) (q : s < t) :
    Bright (current₀ d) P (s⁻¹ • average d.profile.data i (s*z) -
      t⁻¹ • average d.profile.data i (t*z)) := by
  have m : IntervalIntegrable (fun y => s⁻¹ • response d.profile.data i (s*z*y)) volume 0 1 :=
    (interval d.profile.data i (mul_pos p j).le zero_le_one).smul s⁻¹
  have n : IntervalIntegrable (fun y => t⁻¹ • response d.profile.data i (t*z*y)) volume 0 1 :=
    (interval d.profile.data i (mul_pos (p.trans q) j).le zero_le_one).smul t⁻¹
  rw [average,average,← intervalIntegral.integral_smul,← intervalIntegral.integral_smul,
    ← intervalIntegral.integral_sub m n]
  apply bright_average (m.sub n)
  intro y v
  simp only [mul_assoc]
  exact h.bright (response_ratio d r (mul_pos j v.1) p q)

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
