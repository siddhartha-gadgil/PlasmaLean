/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesPath

/-! # Compactness of fast angular rate ratios, including infinite limits -/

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

theorem extract (R : ℝ) (α : ℕ → Fin 6 → ℝ) (p : ∀ n i, 0 ≤ α n i)
    (l : ∀ n, α n 0 ≤ R) (r : ∀ n, α n 2 ≤ R)
    (t : Tendsto (fun n => α n 1) atTop atTop) :
    ∃ a : Rates, ∃ φ : ℕ → ℕ, StrictMono φ ∧ a.Path R (α ∘ φ) := by
  let f (n : ℕ) (i : Fin 6) := ENNReal.ofReal (α n i / α n 1)
  obtain ⟨v,φ,k,h⟩ := CompactSpace.tendsto_subseq f
  have u := t.comp k.tendsto_atTop
  have eq (i : Fin 6) (w : ∀ n, α n i ≤ R) : v i = 0 := by
    have j : Tendsto (fun n => α (φ n) i / α (φ n) 1) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_const_nhds.div_atTop u)
        (fun n => div_nonneg (p _ i) (p _ 1))
        (fun n => div_le_div_of_nonneg_right (w _) (p _ 1))
    exact tendsto_nhds_unique (tendsto_pi_nhds.mp h i)
      (by simpa only [ENNReal.ofReal_zero,Function.comp_def,f] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp j)
  have z : v 1 = 1 := by
    refine tendsto_nhds_unique (tendsto_pi_nhds.mp h 1) (tendsto_const_nhds.congr' ?_)
    filter_upwards [u.eventually (eventually_gt_atTop 0)] with n e
    exact (congrArg ENNReal.ofReal (div_self e.ne') |>.trans ENNReal.ofReal_one).symm
  have keep (i : Fin 6) (b : i < 3) : v i ≠ ⊤ := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · simp [eq 0 l]
    · simp [z]
    · simp [eq 2 r]
  let a : Rates := {
    k := fun i => (v i).toReal
    lost := {i | v i = ⊤}
    pos := fun _ => ENNReal.toReal_nonneg
    zero := fun i j => by change v i = ⊤ at j; simp [j]
    keep := keep
    d := by simp [eq 0 l]
    t := by simp [z]
    e := by simp [eq 2 r] }
  refine ⟨a,φ,k,fun n => p (φ n),fun n => l (φ n),fun n => r (φ n),u,?_,?_⟩
  · intro i b
    refine ((ENNReal.tendsto_toReal (show v i ≠ ⊤ from b)).comp
      (tendsto_pi_nhds.mp h i)).congr' ?_
    exact Eventually.of_forall (fun n => ENNReal.toReal_ofReal (div_nonneg (p _ _) (p _ _)))
  intro i b
  change v i = ⊤ at b
  apply ENNReal.tendsto_ofReal_nhds_top.mp
  rw [← b]
  exact tendsto_pi_nhds.mp h i

end Rates


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
