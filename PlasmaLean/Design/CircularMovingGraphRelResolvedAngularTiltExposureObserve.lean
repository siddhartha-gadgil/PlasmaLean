/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesRest
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesCompact

/-! # An observation clock faster than the tritium rate -/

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


namespace Observe

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
  {a : Rates} {X Y : ℝ → Species.Phase → ℝ} {T η γ R : ℝ}
  {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

open Discrepancy.Comparison

def lift (y : ℕ → ℝ) (α : ℕ → Fin 6 → ℝ) (n : ℕ) (i : Fin 6) :=
  if i = 1 then y n else α n i

@[simp] theorem time (y : ℕ → ℝ) (α : ℕ → Fin 6 → ℝ) (n : ℕ) :
    lift y α n 1 = y n := by simp [lift]

/-- A fast observation clock. Tritium interactions are slow at this
scale, although their absolute rate can be unbounded. -/
structure Path (a : Rates) (R : ℝ) (y : ℕ → ℝ) (α : ℕ → Fin 6 → ℝ) : Prop where
  py : ∀ n, 0 < y n
  pos : ∀ n i, 0 ≤ α n i
  high : Tendsto y atTop atTop
  negligible : Tendsto (fun n => α n 1 / y n) atTop (𝓝 0)
  ratios : a.Path R (lift y α)

theorem Path.left (h : Path a R y α) (n : ℕ) : α n 0 ≤ R := by
  simpa [lift] using h.ratios.left n

theorem Path.right (h : Path a R y α) (n : ℕ) : α n 2 ≤ R := by
  simpa [lift] using h.ratios.right n

theorem extract (R : ℝ) (y : ℕ → ℝ) (α : ℕ → Fin 6 → ℝ) (py : ∀ n, 0 < y n)
    (p : ∀ n i, 0 ≤ α n i) (l : ∀ n, α n 0 ≤ R) (r : ∀ n, α n 2 ≤ R)
    (t : Tendsto y atTop atTop) (h : Tendsto (fun n => α n 1 / y n) atTop (𝓝 0)) :
    ∃ a : Rates, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Path a R (y ∘ φ) (α ∘ φ) := by
  obtain ⟨a,φ,k,j⟩ := Rates.extract R (lift y α) (by
    intro n i
    unfold lift
    split
    · exact (py _).le
    exact p _ _) (by simpa [lift] using l) (by simpa [lift] using r)
      (by simpa only [time] using t)
  exact ⟨a,φ,k,fun n => py _,fun n => p _,t.comp k.tendsto_atTop,h.comp k.tendsto_atTop,j⟩

end Observe


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
