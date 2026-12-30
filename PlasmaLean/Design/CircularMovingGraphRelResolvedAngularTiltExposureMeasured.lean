/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureCompare

/-! # The tritium orbit has no direct velocity current -/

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


variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
  {X : ℝ → Species.Phase → ℝ} {y T η γ : ℝ}

open Discrepancy.Comparison

theorem pulse_zero (y t : ℝ) :
    pulseSlope d₀.profile.data (primary y) t = 0 := by
  simp only [pulseSlope,primary,ite_eq_right (by decide : (0:Fin 6) ≠ 1),
    ite_eq_right (by decide : (2:Fin 6) ≠ 1),zero_smul,zero_add]

theorem moving_mem (q : 0 ≤ y) (l : 0 ≤ t) :
    MemLp (moving d₀ y t) 2 Species.ν := by
  rw [moving_eq]
  exact orbit_mem d₀ _ (mul_nonneg q l)

theorem measured (q : 0 ≤ y) {d : BalancedPulse b W S w Λ L F hi (clock y)}
    (r : Measurement d) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10),
      toCurrent (chargeUnit ε) L (y • (realized (α:=primary y) r 0 t - moving d₀ y t)) =
        y • (d.evolution.J t - current₀ d) := by
  have z := (show MemLp (0 : Species.Phase → ℝ) 2 Species.ν from MemLp.zero)
  have m := realized_rep (α:=primary y) r 0
  have v := primary_pos q
  have a := measured_split v m z (U:=pulseSlope d₀.profile.data (primary y))
    (fun _ j => pulseSlope_ae d₀.profile.data v j)
  filter_upwards [a,m,ae_restrict_mem measurableSet_Ioc] with t h k l
  have b := k.1.sub (moving_mem d₀ q l.1.le)
  erw [pulse_zero,zero_add,← subtract _ _ (b.const_smul t⁻¹) z,
    read_mul _ _ _ b] at h
  rw [read_mul _ _ _ b]
  have u := congrArg (t • ·) h
  rw [smul_inv_smul₀ l.1.ne',smul_inv_smul₀ l.1.ne'] at u
  exact congrArg (y • ·) u.symm


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
