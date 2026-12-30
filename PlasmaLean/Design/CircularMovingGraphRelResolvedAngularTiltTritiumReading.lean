/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumSpecies

/-! # Scalar averages of the electric state on compact tests -/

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

variable {σ : ℝ}

abbrev ScalarState := Lp ℝ 2 (volume : Measure Space)

def value (a : Space → ℝ) : ScalarState :=
  if m : MemLp a 2 volume then m.toLp a else 0

def polar (E : Space) := (Sensor.direction E).compLpL 2 (volume : Measure Space)

def reader (a : Space → ℝ) (E : Space) : MaxwellGroup.State →L[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ ScalarState (value a)).comp (polar E)

theorem value_ae (ha : MemLp a 2 volume) : value a =ᵐ[volume] a := by
  rw [value,dite_eq_left ha]
  exact ha.coeFn_toLp

theorem polar_ae (E : Space) (A : MaxwellGroup.State) :
    ∀ᵐ z, polar E A z = Sensor.direction E (A z) :=
  (Sensor.direction E).coeFn_compLpL A

theorem reader_apply (ha : MemLp a 2 volume) (E : Space) (A : MaxwellGroup.State) :
    reader a E A = ∫ z, a z * Sensor.direction E (A z) := by
  change ⟪value a,polar E A⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [value_ae ha,polar_ae E A] with z h j
  rw [h,j,Real.inner_apply,mul_comm]

theorem value_mem (ca : Continuous a) (ka : HasCompactSupport a) :
    MemLp a 2 volume := ca.memLp_of_hasCompactSupport ka

theorem reader_screen (ha : MemLp a 2 volume) (E : Space) (q : ℝ) (i : Fin 6)
    (h : MemLp H 2 Species.ν)
    (j : ∀ᵐ z ∂Species.ν, z ∈ exteriorSlab L → H z = 0) :
    reader a E (toCurrent q L (screen i H)) =
      charges q i * ∫ z, a z * ∫ p : Space, H (z,i,p) * ⟪Average.V (masses i) p,E⟫ := by
  rw [reader_apply ha,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [screen_current q i E h j] with z w
  rw [w,mul_left_comm]

theorem proper (r : Measurement dc) (H : Species.Phase → ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10),
      (∀ᵐ z ∂Species.ν, z ∈ exteriorSlab L → realized r H t z = 0) := by
  filter_upwards [realized_rep r H] with t h
  apply exterior_zero h.1
  filter_upwards [h.2] with z j
  filter_upwards [j,r.traces.support t z] with p k l m
  exact k.trans (l m)

theorem flux_read (r : Measurement dc) (H : Species.Phase → ℝ) (ha : MemLp a 2 volume)
    (i : Fin 6) (E : Space) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10),
      reader a E (toCurrent (chargeUnit ε) L (screen i (realized r H t))) =
        charges (chargeUnit ε) i * flux r i a E t := by
  filter_upwards [realized_rep r H,proper r H] with t h j
  rw [reader_screen ha E _ _ h.1 j]
  congr 1
  apply integral_congr_ae
  filter_upwards [h.2] with z k
  apply congrArg (a z * ·)
  apply integral_congr_ae
  filter_upwards [species_ae k i] with p hp
  rw [hp]

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
