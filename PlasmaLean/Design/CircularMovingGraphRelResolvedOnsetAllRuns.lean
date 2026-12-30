/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetWeakSlice

/-! # Time slices and a common phase-space bound for all approximations -/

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
open Rel.Kernel.Local.Reaction
open Average (Spacetime)
open Angular

variable {A₁ : ℝ} {u₁ u₂ u₃ : Species.Phase → ℝ} {u₄ : ℕ → Species.Phase → ℝ}
open Discrepancy.Rays
variable {r : Measurement d}


theorem limit_state (d : BalancedPulse b W S w Λ L F hi rate) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10), ∃ f : Species.Phase → ℝ,
      MemLp f 2 Species.ν ∧ reads t L d.evolution.g f ∧
      ∀ᵐ z, ∀ᵐ p ∂Species.μ, f (z,p) = Transport.stateAt L d.evolution.g t z p := by
  filter_upwards [Every.good d.evolution.whole b.box] with t h
  obtain ⟨f,a,c⟩ := h
  have i : MemLp f 2 Species.ν := (Every.env_lp _ b.box _ _ 2).mono'
    a.meas.aestronglyMeasurable (a.bound.mono fun _ j => (Real.norm_of_nonneg j.1).trans_le j.2)
  refine ⟨f,i,?_,c.mono fun _ z => z.symm⟩
  filter_upwards [c] with z v j
  have q := Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod v) j
  filter_upwards [q,cropped_slot d.evolution.sample.bound L (WithLp.toLp 2 (t,z)) j] with p u v
  exact u.symm.trans v

theorem l1_box {g : Species.Total} (b : Mild.Box A₁ g) :
    MemLp (⇑g) 2 Species.ν ∧ ∀ᵐ z ∂Species.ν, ‖g z‖ ≤ A₁ := by
  have e : ∀ᵐ z ∂Species.ν, ‖g z‖ ≤ A₁ :=
    by filter_upwards [b] with _ j; exact (Real.norm_of_nonneg j.1).trans_le j.2
  refine ⟨(memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mpr ?_,e⟩
  apply ((L1.integrable_coeFn g).norm.const_mul A₁).mono'
    ((Lp.aestronglyMeasurable g).norm.pow 2)
  filter_upwards [e] with y h
  change ‖‖g y‖ ^ 2‖ ≤ A₁ * ‖g y‖
  rw [Real.norm_of_nonneg (sq_nonneg _),sq]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg (g y))

theorem all_runs (d : BalancedPulse b W S w Λ L F hi rate) (s : t ∈ Ioc (0:ℝ) 10) (n : ℕ) :
    MemLp (⇑((d.evolution.run n).f t)) 2 Species.ν ∧
      ∀ᵐ z ∂Species.ν, ‖(d.evolution.run n).f t z‖ ≤ b.P.A + t*b.N :=
  l1_box ((d.evolution.run n).full.evolution.box t (Ioc_subset_Icc_self s))

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
