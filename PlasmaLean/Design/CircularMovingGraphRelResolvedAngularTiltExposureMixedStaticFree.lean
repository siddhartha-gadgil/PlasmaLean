/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedStatic

/-! # The three empty product slots do not alter the launch orbit -/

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


variable {X : ℝ → Species.Phase → ℝ}

namespace Mixed

variable {R z : ℝ} {Q : ℝ → ℝ}

def fuels (α : Fin 6 → ℝ) (i : Fin 6) := if i < 3 then α i else 0

theorem Band.fuels_le (h : Band R Q z α) :
    Band R (fun _ => R) z (fuels α) := by
  refine ⟨?_,h.tritium,?_,?_,?_⟩
  · intro i
    unfold fuels
    split
    · exact h.pos i
    exact le_rfl
  · exact h.left
  · exact h.right
  intro i a
  have u := (h.pos 0).trans h.left
  fin_cases i
  · exact h.left
  · exact False.elim (a rfl)
  · exact h.right
  all_goals exact u

theorem part_vanish (k : Angular.Mode) (v : Space) :
    Angular.part k (fun _ => 0) v = 0 := by
  cases k <;> simp [Angular.part,Angular.mean,Angular.odd,Angular.cross,Angular.average]

theorem piece_vanish (D : Data) (m : Fin 6) (i : ¬m < 3) (p u : Space) (k : Angular.Mode) :
    piece x e D k m p u = 0 := by
  have a : (fun v => launch x e D (p,m,v)) = fun _ => 0 := by
    funext v
    fin_cases m <;> first | contradiction | rfl
  rw [piece,a,part_vanish]

theorem moving_fuels (d₀ : BalancedPulse b W S w Λ L F hi rate) (α : Fin 6 → ℝ) :
    moving d₀ (fuels α) = moving d₀ α := by
  funext t z
  rcases z with ⟨u,j,v⟩
  rw [moving,moving,angular_formula,angular_formula]
  by_cases h : j < 3
  · simp only [clock,fuels,ite_eq_left h]
  simp only [piece_vanish _ j h,mul_zero,add_zero]


/-- The three reaction products can scatter arbitrarily fast. Only the launched
electrons and deuterons need a rate bound in the static estimate. -/
theorem static_free (d₀ : BalancedPulse b W S w Λ L F hi rate)
    {R : ℝ}
    (T : ℝ) {η : ℝ} (p : 0 < η) :
    ∀ᶠ y : ℝ in atTop, ∀ {Q : ℝ → ℝ}, ∀ α, Band R Q y α → ∀ t > (0:ℝ), y*t ≤ T →
      Angular.Bound (moving d₀ α t - Exposure.moving d₀ y t) η ∧
      Angular.Bound (transport d₀ (moving d₀ α t) - transport d₀ (Exposure.moving d₀ y t)) η := by
  have z : Tendsto (fun y : ℝ => R / y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [static_near d₀ (R:=R) (Q:=fun _ => R) z T p] with y h
  intro Q α a
  simpa only [moving_fuels] using h _ a.fuels_le

end Mixed

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
