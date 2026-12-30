/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumCold

/-! # Pointwise budget for spatially weighted moments -/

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


namespace Tritium
open Relaxation Conduction.Transit.Heat Sample Transport Rel.Average
open Rel.Transfer Rel.Kernel.Local.Reaction
variable {a h g : Space → ℝ} {i : Fin 6}

variable {β' : Fin 6 → ℝ} {dd : BalancedPulse b W S w Λ L F hi (fun i z => β' i/z^3)}
  {r : Measurement dc} {r' : Measurement dd} {U : Set Space} {H : Species.Phase → ℝ}

variable {G G' : Space → Space → ℝ} {C R : ℝ}

structure LocalProbe (G : Space → Space → ℝ) (U : Set Space) (L : ℝ)
    (A : MaxwellGroup.State) (C : ℝ) : Prop where
  meas : Measurable (Function.uncurry G)
  cont : ∀ z, Continuous (G z)
  supp : ∀ z, HasCompactSupport (G z)
  pos : 0 ≤ C
  cost : ∀ z ∈ U, ∀ p, ‖p‖ ≤ L → ‖G z p‖ ≤ C*(1+‖A z‖)

def score (r : Measurement d) (i : Fin 6) (G : Space → Space → ℝ) (t : ℝ) (U : Set Space) :=
  ∫ z in U, Relaxation.sample i (G z) (r.cells t z)

theorem LocalProbe.measurable (l : LocalProbe G U L A C)
    (g : Good r K t) (i : Fin 6) :
    AEStronglyMeasurable (fun z => Relaxation.sample i (G z) (r.cells t z)) volume := by
  let f := fun y : Space × Space => Angular.slot (realized r 0 t) i y * G y.1 y.2
  have h : AEStronglyMeasurable f (volume.prod volume) :=
    (slot_mem g.mem i).aestronglyMeasurable.mul l.meas.aestronglyMeasurable
  have e : StronglyMeasurable (Function.uncurry (fun z p => h.mk f (z,p))) :=
    h.stronglyMeasurable_mk
  have l₀ : StronglyMeasurable (fun z : Space => ∫ p : Space, h.mk f (z,p)) :=
    e.integral_prod_right
  refine l₀.aestronglyMeasurable.congr ?_
  filter_upwards [Measure.ae_ae_of_ae_prod h.ae_eq_mk,g.exact] with z m v
  apply integral_congr_ae
  filter_upwards [m,species_ae v i] with p hp w
  rw [← hp]
  exact congrArg (· * G z p) w

theorem LocalProbe.integrable (l : LocalProbe G U L A C)
    (g : Good r K t) (i : Fin 6) (u : IsCompact U) :
    IntegrableOn (fun z => Relaxation.sample i (G z) (r.cells t z)) U := by
  have m := self_bound g.mem
  refine (((budget_ok m u i L (A:=A) le_rfl).1.const_mul C).mono'
    (l.measurable g i).restrict ?_)
  filter_upwards [ae_restrict_mem u.measurableSet,ae_restrict_of_ae g.exact,
    ae_restrict_of_ae (slot_mem g.mem i).integrable_sq.prod_right_ae] with z hz m a
  refine slice_le l.pos a ?_ ?_
  · filter_upwards [species_ae (r.traces.support t z) i] with p h hp
    rw [h (mt mem_closedBall_zero_iff.mp hp.not_ge),zero_mul]
  filter_upwards [species_ae m i,species_ae (r.traces.support t z) i] with p h y
  by_cases j : ‖p‖ ≤ L
  · rw [norm_mul,← h]
    exact (mul_le_mul_of_nonneg_left (l.cost z hz p j) (norm_nonneg _)).trans_eq (by ring)
  rw [y (mt mem_closedBall_zero_iff.mp j),zero_mul,norm_zero]
  exact mul_nonneg l.pos (by positivity)

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
