/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumCurrent
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveMaxwell

/-! # Arbitrary scaled launch exposures in the Maxwell norm -/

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

variable {a : Spectrum} {X Y : ℝ → Species.Phase → ℝ} {T η γ R : ℝ}
    {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}


theorem Path.limit (h : a.Path R y α) (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (p : 0 < η) :
    ∀ᶠ n in atTop, ∀ d : BalancedPulse b W S w Λ L F hi (Mixed.clock (α n)), Measurement d →
      ‖normalizedChange d (y n)⁻¹ -
        (a.signal d₀ + pulseSlope d₀.profile.data (α n) 0)‖ ≤ η := by
  simpa only [one_div,one_pow,div_one,signal] using
    Observe.maxwell d₀ h.pos h.left h.right h.high (a.slope d₀) zero_lt_one
      (a.slope_cont d₀) (h.current_limit d₀ zero_lt_one) η p

/-- Compactification at the actual observation time rather than a selected
species rate. This includes the case of arbitrarily large tritium exposure.
All measured solutions along the subsequence use the same response. -/
theorem subsequence (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (R : ℝ) (y : ℕ → ℝ) (α : ℕ → Fin 6 → ℝ) (py : ∀ n, 0 < y n)
    (p : ∀ n i, 0 ≤ α n i) (l : ∀ n, α n 0 ≤ R) (r : ∀ n, α n 2 ≤ R)
    (t : Tendsto y atTop atTop) :
    ∃ a : Spectrum, ∃ φ : ℕ → ℕ, StrictMono φ ∧ a.Path R (y ∘ φ) (α ∘ φ) ∧
      ∀ η > (0:ℝ), ∀ᶠ n in atTop,
      ∀ d : BalancedPulse b W S w Λ L F hi (Mixed.clock (α (φ n))), Measurement d →
        ‖normalizedChange d (y (φ n))⁻¹ -
          (a.signal d₀ + pulseSlope d₀.profile.data (α (φ n)) 0)‖ ≤ η := by
  obtain ⟨a,φ,c,h⟩ := extract R y α py p l r t
  exact ⟨a,φ,c,h,fun _ u => h.limit d₀ u⟩

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
