/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumLoss

/-! # Negative cross-correlation on an exposed cold patch -/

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

variable {θ : ℝ → Fin 6 → ℝ}
    {device : ∀ t : ℝ, BalancedPulse b W S w Λ L F hi (fun i z => θ t i/z^3)}

open Sensor
variable {E : Space}

theorem opposite_inner {X Y : Lp ℝ 2 (volume.restrict U)}
    (u : IsOpen U) (v : U.Nonempty)
    (h : ∀ᵐ z ∂volume.restrict U, X z < 0 ∧ 0 < Y z) : ⟪X,Y⟫ < 0 := by
  have m : 0 < volume.restrict U univ := by simpa using u.measure_pos volume v
  let g := fun z => -⟪X z,Y z⟫
  have j : ∀ᵐ z ∂volume.restrict U, 0 < g z := by
    filter_upwards [h] with z hz
    unfold g
    rw [Real.inner_apply,neg_pos]
    exact mul_neg_of_neg_of_pos hz.1 hz.2
  have q : 0 < volume.restrict U (Function.support g) := by
    refine m.trans_le (measure_mono_ae ?_)
    filter_upwards [j] with z hz _
    exact hz.ne'
  have y := (integral_pos_iff_support_of_nonneg_ae (f:=g) (j.mono (fun _ p => p.le))
    (L2.integrable_inner (𝕜:=ℝ) X Y).neg).mpr q
  unfold g at y
  rwa [integral_neg,neg_pos,← L2.inner_def] at y

def Counterflow (d : BalancedPulse b W S w Λ L F hi rate) (U : Set Space) (E : Space) :=
  ⟪Sensor.probe U E (scatter d.profile.data 0),Sensor.probe U E (isolated d 1)⟫ < 0

theorem counterflow (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (r : Measurement dc) (p : ∀ i, 0 ≤ α i)
    (op : IsOpen U) (n : U.Nonempty)
    (h : ∀ᵐ z ∂volume.restrict U,
      0 < component d₀ E z ∧ Sensor.direction E (scatter d₀.profile.data 0 z) < 0) :
    Counterflow d₀ U E := by
  unfold Counterflow
  apply opposite_inner op n
  filter_upwards [h,probe_ae U E (scatter d₀.profile.data 0),
    probe_ae U E (isolated d₀ 1),ae_restrict_of_ae (component_ae d₀ r p E)] with z a b c d
  exact ⟨b.trans_lt a.2,a.1.trans_eq (c.trans d).symm⟩

theorem Counterflow.excess (q : Counterflow d U E) :
    ∀ᶠ R : ℝ in atTop, ‖Sensor.probe U E (affine d R 0)‖ <
      ‖Sensor.probe U E (affine d R 0 - isolated d 1)‖ := by
  let Y := Sensor.probe U E (isolated d 1)
  let B := Sensor.probe U E (intercept d)
  let A := Sensor.probe U E (scatter d.profile.data 0)
  have p : 0 < -⟪A,Y⟫ := neg_pos.mpr q
  filter_upwards [eventually_gt_atTop (⟪B,Y⟫ / -⟪A,Y⟫)] with R h
  have x : ⟪Sensor.probe U E (affine d R 0),Y⟫ < 0 := by
    rw [affine,zero_smul,add_zero,map_add,map_smul,inner_add_left,real_inner_smul_left]
    change R * ⟪A,Y⟫ + ⟪B,Y⟫ < 0
    linarith [(div_lt_iff₀ p).mp h]
  rw [map_sub]
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [norm_sub_sq_real]
  change _ < _ - 2*⟪_,Y⟫ + ‖Y‖^2
  linarith [sq_nonneg ‖Y‖]

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
