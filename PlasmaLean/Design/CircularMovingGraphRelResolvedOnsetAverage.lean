/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetSection

/-! # Phase-space errors give controlled currents in Maxwell energy space -/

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
variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {k : Mode} {i : Fin 6}

variable {f : Species.Phase → ℝ}

theorem sections (hf : MemLp f 2 Species.ν) :
    ∀ᵐ x, MemLp (fun p => f (x,p)) 2 Species.μ := by
  filter_upwards [hf.aestronglyMeasurable.prodMk_left,hf.integrable_sq.prod_right_ae] with x a b
  exact (memLp_two_iff_integrable_sq a).mpr b

theorem currentPart_bound (q L : ℝ) (hf : MemLp f 2 Species.ν) :
    MemLp (currentPart q L f) 2 volume ∧
    (∫ x, ‖currentPart q L f x‖^2) ≤
      (∫ y, f y^2 ∂Species.ν) * flowCost (charges q) L := by
  have m : AEStronglyMeasurable (currentPart q L f) volume :=
    AEStronglyMeasurable.integral_prod_right'
      (f:=fun y : Species.Phase => f y • cutoffWeight q L y.2)
      (hf.aestronglyMeasurable.smul ((cutoff_meas _ _).comp measurable_snd).aestronglyMeasurable)
  have i := hf.integrable_sq.integral_prod_left.mul_const (flowCost (charges q) L)
  have b : ∀ᵐ x, ‖currentPart q L f x‖^2 ≤
      (∫ p, f (x,p)^2 ∂Species.μ) * flowCost (charges q) L :=
    (sections hf).mono fun _ h => (section_bound q L h).2
  have j : Integrable (fun x => ‖currentPart q L f x‖^2) volume := by
    apply i.mono' (m.norm.pow _)
    filter_upwards [b] with x h
    rwa [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨(memLp_two_iff_integrable_sq_norm m).mpr j,?_⟩
  rw [Species.ν,integral_prod _ hf.integrable_sq,← integral_mul_const]
  exact integral_mono_ae j i b

def toCurrent (q L : ℝ) (f : Species.Phase → ℝ) : MaxwellGroup.State :=
  if h : MemLp f 2 Species.ν then (currentPart_bound q L h).1.toLp _ else 0

theorem toCurrent_eq (q L : ℝ) (hf : MemLp f 2 Species.ν) :
    ⇑(toCurrent q L f) =ᵐ[volume] currentPart q L f := by
  simp only [toCurrent,dite_eq_left hf]
  exact (currentPart_bound q L hf).1.coeFn_toLp

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
