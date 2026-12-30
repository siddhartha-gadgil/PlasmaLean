/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveProjection
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesDifference

/-! # Comparison with the angular generator at the physical tritium rate -/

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

theorem Path.generator_eq (h : Path a R y α) (j : a.Pair X Y) (n : ℕ)
    (u : ∀ i ∈ a.lost, 0 < lift y α n i) (s : ℝ) :
    (y n)⁻¹ • generator (α n) (a.shifted X Y (lift y α n) s) =
      generator a.k (X s) + generator 1 (Y s) - generator (primary 1) (X s) +
      Rates.scale (a.error (lift y α n)) (generator 1 (X s)) +
      (α n 1 / y n) • generator (primary 1) (X s) := by
  have v := j.generator_eq (g:=lift y α n) (by rw [time]; exact h.py n) u s
  rw [time] at v
  rw [sub_add_eq_add_sub,← v]
  funext z
  rcases z with ⟨x,i,p⟩
  by_cases k : i = 1
  · subst i
    have e : (1:Fin 6) ∉ a.lost := a.keep 1 (by decide)
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,generator,Rates.shifted,Rates.scale,
      j.off _ e,zero_mul,add_zero,time,primary,ite_eq_left,smul_eq_mul]
    have := h.py n
    field_simp
    ring
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,generator,primary,ite_eq_right k,
    lift,zero_div,zero_mul,sub_zero,smul_zero,add_zero]

end Observe


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
