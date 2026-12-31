/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesCover
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesCompact

/-! # All angular exposures at an independent observation time -/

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

end Spectrum

/-- Angular exposures measured in units of the observation time. A lost
slot has infinite integrated exposure on every positive fraction of this
time. In particular the tritium rate need not set the time scale. -/
structure Spectrum where
  k : Fin 6 → ℝ
  lost : Set (Fin 6)
  pos : ∀ i, 0 ≤ k i
  zero : ∀ i ∈ lost, k i = 0

namespace Spectrum

def finite (u : Fin 6 → ℝ) : Spectrum where
  k i := max 0 (u i)
  lost := ∅
  pos _ := le_max_left ..
  zero _ i := i.elim

def atTime (α : Fin 6 → ℝ) (t : ℝ) := finite (fun i => α i*t)

structure Path (a : Spectrum) (R : ℝ) (y : ℕ → ℝ) (α : ℕ → Fin 6 → ℝ) : Prop where
  py : ∀ n, 0 < y n
  pos : ∀ n i, 0 ≤ α n i
  left : ∀ n, α n 0 ≤ R
  right : ∀ n, α n 2 ≤ R
  high : Tendsto y atTop atTop
  finite : ∀ i ∉ a.lost, Tendsto (fun n => α n i / y n) atTop (𝓝 (a.k i))
  diverge : ∀ i ∈ a.lost, Tendsto (fun n => α n i / y n) atTop atTop

theorem extract (R : ℝ) (y : ℕ → ℝ) (α : ℕ → Fin 6 → ℝ) (py : ∀ n, 0 < y n)
    (p : ∀ n i, 0 ≤ α n i)
    (l : ∀ n, α n 0 ≤ R) (r : ∀ n, α n 2 ≤ R)
    (t : Tendsto y atTop atTop) :
    ∃ a : Spectrum, ∃ φ : ℕ → ℕ, StrictMono φ ∧ a.Path R (y ∘ φ) (α ∘ φ) := by
  let f (n : ℕ) (i : Fin 6) := ENNReal.ofReal (α n i / y n)
  obtain ⟨v,φ,k,h⟩ := CompactSpace.tendsto_subseq f
  have u := t.comp k.tendsto_atTop
  let a : Spectrum := {
    k := fun i => (v i).toReal
    lost := {i | v i = ⊤}
    pos := fun _ => ENNReal.toReal_nonneg
    zero := fun i j => by change v i = ⊤ at j; simp [j] }
  refine ⟨a,φ,k,fun n => py (φ n),fun n => p (φ n),fun n => l (φ n),fun n => r (φ n),u,?_,?_⟩
  · intro i b
    refine ((ENNReal.tendsto_toReal (show v i ≠ ⊤ from b)).comp
      (tendsto_pi_nhds.mp h i)).congr' ?_
    exact Eventually.of_forall (fun n => ENNReal.toReal_ofReal (div_nonneg (p _ _) (py _).le))
  intro i b
  change v i = ⊤ at b
  apply ENNReal.tendsto_ofReal_nhds_top.mp
  rw [← b]
  exact tendsto_pi_nhds.mp h i

variable (a : Spectrum)
    {X Y : ℝ → Species.Phase → ℝ} {T η γ R : ℝ}

def rhs (X Y : ℝ → Species.Phase → ℝ) (s : ℝ) (z : Species.Phase) :=
  deriv (fun t => X t z) s - generator a.k (X s) z - generator 1 (Y s) z

structure Pair (X Y : ℝ → Species.Phase → ℝ) : Prop where
  lead : Trial X
  aux : Profile Y
  radial : ∀ i ∈ a.lost, ∀ s x p p', ‖p‖ = ‖p'‖ → X s (x,i,p) = X s (x,i,p')
  off : ∀ i ∉ a.lost, ∀ s x p, Y s (x,i,p) = 0

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
