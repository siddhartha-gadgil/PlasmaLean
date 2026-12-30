/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesPath
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesPair

/-! # Scaling the auxiliary trial back to the unresolved species -/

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


namespace Rates
variable (a : Rates)
  {X Y : ℝ → Species.Phase → ℝ} {y T η γ R : ℝ} {Q : ℝ → ℝ}

def factor (g : Fin 6 → ℝ) (i : Fin 6) :=
  if i ∈ a.lost then g 1 / g i else 0

def error (g : Fin 6 → ℝ) (i : Fin 6) :=
  if i ∈ a.lost then 0 else g i / g 1 - a.k i

def scale (c : Fin 6 → ℝ) (f : Species.Phase → ℝ) (z : Species.Phase) :=
  f z * c z.2.1

def shifted (X Y : ℝ → Species.Phase → ℝ) (g : Fin 6 → ℝ) (s : ℝ) :=
  X s + scale (a.factor g) (Y s)

variable {a} {α : ℕ → Fin 6 → ℝ}

theorem Path.factor_small (h : a.Path R α) :
    Tendsto (fun n => a.factor (α n)) atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  by_cases j : i ∈ a.lost
  · refine (h.diverge i j).inv_tendsto_atTop.congr' ?_
    exact Eventually.of_forall fun n => by simp [factor,j]
  simp [factor,j]

theorem Path.error_small (h : a.Path R α) :
    Tendsto (fun n => a.error (α n)) atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  by_cases j : i ∈ a.lost
  · simp [error,j]
  simpa [error,j]
    using (h.finite i j).sub_const (a.k i)

theorem Path.active (h : a.Path R α) :
    ∀ᶠ n in atTop, ∀ i ∈ a.lost, 0 < α n i := by
  rw [eventually_all]
  intro i
  by_cases j : i ∈ a.lost
  · filter_upwards [(h.diverge i j).eventually (eventually_gt_atTop 0)] with n b _
    exact (h.pos n i).lt_of_ne fun e => (by simp [← e] at b)
  exact Eventually.of_forall fun _ e => False.elim (j e)

theorem scaled_profile (c : Fin 6 → ℝ) (h : Profile Y) :
    Profile (fun t => scale c (Y t)) :=
  h.mul (Y:=fun _ z => c z.2.1) (fun i => contDiff_const (c:=c i))

theorem Pair.shift_profile (h : a.Pair X Y) (g : Fin 6 → ℝ) :
    Profile (a.shifted X Y g) :=
  h.lead.toProfile.add (scaled_profile _ h.aux)

end Rates


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
