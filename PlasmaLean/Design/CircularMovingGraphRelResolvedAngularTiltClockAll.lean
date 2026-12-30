/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltClockPolarized

/-! # A common accuracy interval in all measured directions -/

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

/-- All species enter this sufficient time scale at small active rate.
At large active rate only the two dipoles matter. -/
def earlyClock (R : ℝ) (α : Fin 6 → ℝ) :=
  if R ≤ 1+α 0+α 2 then 1+α 0+α 2 else Angular.six α

theorem clock_bounds (R : ℝ) (α : Fin 6 → ℝ) :
    earlyClock R α ∈ Icc (1+α 0+α 2) (Angular.six α) := by
  unfold earlyClock
  split
  · exact ⟨le_rfl,six_le _⟩
  exact ⟨six_le _,le_rfl⟩

/-- For every nonnegative rate vector, a simultaneous relative-accuracy
interval of length `a / earlyClock R α`. Accuracy at any positive time
in the pulse requires that time to be at most `B / (1+α_D+α_e)`. -/
theorem Polarized.all_timing {m : ℝ → ℝ} {C η : ℝ}
    (h : Polarized d m C) (q : 0 < δ) (j : η ∈ Ioo (0:ℝ) 1) :
    ∃ R > (0:ℝ), ∃ a ∈ Ioc (0:ℝ) 1, ∃ B > (0:ℝ),
    ∀ ξ : Fin 6 → ℝ, (∀ i, 0 ≤ ξ i) →
    ∀ y : BalancedPulse b W S w Λ L F hi (fun i z => ξ i/z^3), ∀ r : Measurement y,
      let k := 1+ξ 0+ξ 2
      let l := earlyClock R ξ
      Agreement d r δ η (a*k/l) B ∧ (a*k/l)/k = a/l := by
  obtain ⟨R,o,a,u,B,w,f⟩ := h.six_timing q j
  refine ⟨R,o,a,u,B,w,?_⟩
  intro ξ p y r k l
  have i : 1 ≤ k := (le_add_of_nonneg_right (p 0)).trans (le_add_of_nonneg_right (p 2))
  have pk : 0 < k := zero_lt_one.trans_le i
  have b : k ≤ l := (clock_bounds R ξ).1
  have n : 1 ≤ l/k := (one_le_div pk).mpr b
  have t : R ≤ k ∨ ‖ξ‖ ≤ l/k*k := by
    rw [div_mul_cancel₀ _ pk.ne']
    exact or_iff_not_imp_left.mpr (fun m => by
      rw [show l = Angular.six ξ from ite_eq_right m]
      exact le_max_right ..)
  refine ⟨?_,by field_simp⟩
  rw [show a*k/l = a/(l/k) by rw [div_div_eq_mul_div] ]
  exact f ξ p y r _ n t

end Sensor

end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
