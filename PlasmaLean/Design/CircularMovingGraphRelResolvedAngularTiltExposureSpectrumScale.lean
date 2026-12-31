/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumData
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesReading

/-! # A scaled auxiliary term for every divergent species -/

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
namespace Spectrum

open Rates (scale scale_small scaled_profile)
variable (a : Spectrum)

def factor (z : ℝ) (g : Fin 6 → ℝ) (i : Fin 6) :=
  if i ∈ a.lost then z / g i else 0

def error (z : ℝ) (g : Fin 6 → ℝ) (i : Fin 6) :=
  if i ∈ a.lost then 0 else g i / z - a.k i

def shifted (X Y : ℝ → Species.Phase → ℝ) (z : ℝ) (g : Fin 6 → ℝ) (s : ℝ) :=
  X s + scale (a.factor z g) (Y s)

variable {a : Spectrum} {X Y : ℝ → Species.Phase → ℝ} {T η γ R : ℝ}
    {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}
theorem Path.factor_small (h : a.Path R y α) :
    Tendsto (fun n => a.factor (y n) (α n)) atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  by_cases j : i ∈ a.lost
  · refine (h.diverge i j).inv_tendsto_atTop.congr' ?_
    exact Eventually.of_forall fun n => by simp [factor,j]
  simp [factor,j]

theorem Path.error_small (h : a.Path R y α) :
    Tendsto (fun n => a.error (y n) (α n)) atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  by_cases j : i ∈ a.lost
  · simp [error,j]
  simpa [error,j]
    using (h.finite i j).sub_const (a.k i)

theorem Path.active (h : a.Path R y α) :
    ∀ᶠ n in atTop, ∀ i ∈ a.lost, 0 < α n i := by
  rw [eventually_all]
  intro i
  by_cases j : i ∈ a.lost
  · filter_upwards [(h.diverge i j).eventually (eventually_gt_atTop 0)] with n b _
    exact (h.pos n i).lt_of_ne fun e => (by simp [← e] at b)
  exact Eventually.of_forall fun _ e => False.elim (j e)

theorem Pair.shift_profile (h : a.Pair X Y) (z : ℝ) (g : Fin 6 → ℝ) :
    Profile (a.shifted X Y z g) :=
  h.lead.toProfile.add (scaled_profile _ h.aux)

theorem Path.near (h : a.Path R y α) (j : a.Pair X Y) (q L T : ℝ) (p : 0 < η) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc (0:ℝ) T,
      ‖current q L (pack (a.shifted X Y (y n) (α n) s)) - current q L (pack (X s))‖ ≤ η := by
  obtain ⟨B,_,l⟩ := Rates.bounded j.aux T
  let C := Real.sqrt (flowCost (charges q) L)
  have c : 0 ≤ C := Real.sqrt_nonneg _
  have u : 0 < η/(C+1) := by positivity
  filter_upwards [scale_small l h.factor_small u] with n v s m
  rw [current_pack _ _ ((j.shift_profile (y n) (α n)).test s).mem]
  refine (current_gap q L (j.lead.test s).mem (show Angular.Bound
    (a.shifted X Y (y n) (α n) s - X s) (η/(C+1)) by
      rw [shifted,add_sub_cancel_left]
      exact v s m)).trans ?_
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) u.le).trans_eq
    (div_mul_cancel₀ η (by positivity : C+1 ≠ 0))

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
