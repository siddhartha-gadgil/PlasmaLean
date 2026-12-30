/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumMatching

/-! # Resolving the regular coefficient into one-species currents -/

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

def screen (i : Fin 6) (H : Species.Phase → ℝ) :=
  {z : Species.Phase | z.2.1 = i}.indicator H

theorem screen_meas (i : Fin 6) : MeasurableSet {z : Species.Phase | z.2.1 = i} :=
  measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const

theorem screen_mem (i : Fin 6) (h : MemLp H 2 Species.ν) :
    MemLp (screen i H) 2 Species.ν := h.indicator (screen_meas i).nullMeasurableSet

theorem screen_bound (i : Fin 6) (h : Angular.Bound H K) :
    Angular.Bound (screen i H) K :=
  Angular.Bound.of_eLpNorm (screen_mem i h.mem)
    ((eLpNorm_indicator_le (p:=2) (μ:=Species.ν) H (screen_meas i).nullMeasurableSet).trans h.eLp)
    h.nonneg

theorem screen_support (i : Fin 6)
    (h : ∀ᵐ z ∂Species.ν, z ∈ exteriorSlab L → H z = 0) :
    ∀ᵐ z ∂Species.ν, z ∈ exteriorSlab L → screen i H z = 0 := by
  filter_upwards [h] with z m j
  exact indicator_apply_eq_zero.mpr (fun _ => m j)

theorem direction_weight (q : ℝ) (i : Fin 6) (E p : Space) :
    Sensor.direction E (Species.weight masses (charges q) (i,p)) =
      charges q i * ⟪Average.V (masses i) p,E⟫ := by
  rw [Species.weight,map_smul]
  change charges q i * ⟪E,readE (electricMap (Average.V (masses i) p))⟫ = _
  rw [read_source,real_inner_comm]

theorem screen_current (q : ℝ) (i : Fin 6) (E : Space) (h : MemLp H 2 Species.ν)
    (j : ∀ᵐ z ∂Species.ν, z ∈ exteriorSlab L → H z = 0) :
    ∀ᵐ z, Sensor.direction E (toCurrent q L (screen i H) z) = charges q i *
      ∫ p : Space, H (z,i,p) * ⟪Average.V (masses i) p,E⟫ := by
  have m := screen_mem i h
  filter_upwards [toCurrent_eq q L m,uncut_part q m (screen_support i j)] with z w u
  rw [w,u.2,← (Sensor.direction E).integral_comp_comm u.1,
    integral_prod _ ((Sensor.direction E).integrable_comp u.1),integral_count,
    Finset.sum_eq_single i]
  · rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    rw [map_smul,smul_eq_mul,direction_weight,screen,indicator_of_mem (by exact rfl)]
    ring
  · intro k _ ne
    apply integral_eq_zero_of_ae
    filter_upwards with p
    rw [screen,indicator_of_notMem (by exact ne),zero_smul,map_zero]
    rfl
  simp

def isolated (d : BalancedPulse b W S w Λ L F hi rate) (i : Fin 6) :=
  toCurrent (chargeUnit ε) L (screen i (regularSlope d))

theorem component_ae (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (r : Measurement dc) (q : ∀ j, 0 ≤ α j) (E : Space) :
    ∀ᵐ z, Sensor.direction E (isolated d₀ 1 z) = component d₀ E z := by
  obtain ⟨_,j,h⟩ := matched_phase r q
  refine screen_current _ _ _ (regularSlope_mem d₀) ?_
  filter_upwards [inherited j h,regular_congr d₀ dc] with z p s hz
  exact s.trans (p hz)

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
