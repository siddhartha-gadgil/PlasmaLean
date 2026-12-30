/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveDifference
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesJump

/-! # Small residual for the unrelaxed tritium trial -/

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

variable {G : Species.Phase → ℝ}

theorem Path.jump (h : Path a R y α) (j : a.Pair X Y)
    (v : ∀ s, a.rhs X Y s = G - generator (primary 1) (X s))
    {f : Species.Phase → ℝ} (b : Angular.Bound (f-G) η)
    (T : ℝ) (p : 0 < η) :
    ∀ᶠ n in atTop, ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ r ∈ Icc (0:ℝ) T,
      let V := a.shifted X Y (lift y α n) r
      Angular.Bound (f - forced (a.shifted X Y (lift y α n)) r +
        ((y n)⁻¹ • Angular.jump (Mixed.clock (α n)) δ V - lap V)) (2*η) := by
  obtain ⟨A,_,g⟩ := generator_bounded j.lead.toProfile T
  obtain ⟨B,_,d⟩ := Rates.bounded (Rates.time_profile j.aux) T
  have e : 0 < η/4 := by positivity
  let c (n : ℕ) (i : Fin 6) := α n 1 / y n * primary 1 i
  have l : Tendsto c atTop (𝓝 0) := tendsto_pi_nhds.mpr fun i => by
    simpa [c] using h.negligible.mul_const (primary 1 i)
  filter_upwards [Rates.scale_small g h.ratios.error_small e,
    Rates.scale_small d h.ratios.factor_small e,Rates.scale_small g l e,
    h.ratios.active] with n w k a₀ u

  filter_upwards [generator_scaled (j.shift_profile (lift y α n)) T (h.py n)
    (h.pos n) e] with δ z s m
  dsimp only
  rw [h.difference j n u s δ (v s),show (α n 1 / y n) • generator (primary 1) (X s) =
    Rates.scale (c n) (generator 1 (X s)) by
      funext x
      simp only [Pi.smul_apply,smul_eq_mul,Rates.scale,c,generator,Pi.one_apply]
      ring]
  exact ((((b.add (w s m)).sub (k s m)).add (a₀ s m)).add (z s m)).mono (le_of_eq (by ring))

end Observe


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
