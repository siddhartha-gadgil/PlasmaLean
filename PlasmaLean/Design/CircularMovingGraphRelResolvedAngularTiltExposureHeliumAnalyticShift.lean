/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumAnalyticDecay

/-! # Compactness of the additive zero-time slope -/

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


namespace Helium

/-- Only deuterium and electron dipoles contribute. Compactness of those two
rates suffices for a joint subsequence of the shifts in the Maxwell norm. -/
theorem shift_subseq (d₀ : BalancedPulse b W S w Λ L F hi rate) (R : ℝ)
    (α : ℕ → Fin 6 → ℝ) (p : ∀ n i, 0 ≤ α n i)
    (l : ∀ n, α n 0 ≤ R) (r : ∀ n, α n 2 ≤ R) :
    ∃ J : MaxwellGroup.State, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => pulseSlope d₀.profile.data (α (φ n)) 0) atTop (𝓝 J) := by
  let v (n : ℕ) := (α n 0,α n 2)
  have h : ∀ n, v n ∈ Icc (0:ℝ) R ×ˢ Icc (0:ℝ) R :=
    fun n => ⟨⟨p n 0,l n⟩,⟨p n 2,r n⟩⟩
  obtain ⟨u,_,φ,k,g⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq h
  refine ⟨u.1 • scatter d₀.profile.data 0 + u.2 • scatter d₀.profile.data 2,φ,k,?_⟩
  have a : Tendsto (fun n => α (φ n) 0) atTop (𝓝 u.1) := (continuous_fst.tendsto u).comp g
  have c : Tendsto (fun n => α (φ n) 2) atTop (𝓝 u.2) := (continuous_snd.tendsto u).comp g
  have e := (a.smul_const (scatter d₀.profile.data 0)).add
    (c.smul_const (scatter d₀.profile.data 2))
  exact e.congr' (Eventually.of_forall fun n => (pulseSlope_zero d₀.profile.data (α (φ n))).symm)

end Helium

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
