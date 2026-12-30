/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticRapidResidence

/-! # Rapid first-contact count in units of the enclosed launch inventory -/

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

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}


open Gross.Tree.Kinetic

namespace Orbit

variable {A D U : Set Space} {B : Space → Space} {k : Collar B}
    {K C P : ℝ} {i : Fin 4} {R : Measure Book} {r : Measurement d}

variable {V Δ : ℝ} {H : Set Space}
open Gross.Tree.Kinetic.Joint

namespace Magnetic

variable {m : Mask k} {ℓ ρ : ℝ}

variable {L₀ M₀ t : ℝ} {j : PulseSpecies}

namespace Rapid


def coefficient (b : Family J x (Spatial.chargeUnit ε) M 10) (j : PulseSpecies)
    (H : Set Space) (M₀ L₀ : ℝ) :=
  3 * M₀ * L₀ * density b (position j) / Gross.initial H j

theorem rapid_fraction (h : Measured r y K C) (f : Surface k v ε W U M₀)
    (o : expand Λ k.Ω ⊆ shieldInner v W w Λ)
    (obs : ObservationDomain v W w Λ A D)
    (g : Gross.Tree.Kinetic.Process D r.system (position j) R)
    (u : Support b (position j) P) (s : Ready k (position j) P L₀)
    (q₀ : 1 ≤ SI.light*Λ) (a : 1 ≤ α (position j).castSucc.castSucc) (p : 0 < L₀)
    (c : 10*(L₀ / (Real.sqrt (α (position j).castSucc.castSucc) * (SI.light*Λ))) < k.δ)
    (t₀ : 3*(L₀ / (Real.sqrt (α (position j).castSucc.castSucc) * (SI.light*Λ))) ≤ 1/2)
    (me : MeasurableSet H) (vol : 0 < volume.real H)
    (sh : expand Λ H ⊆ shieldInner v W w Λ) :
    AllContacts R U H (SI.light*Λ) (coefficient b j H M₀ L₀ /
      (Real.sqrt (α (position j).castSucc.castSucc) * (SI.light*Λ))) := by
  let Z := Real.sqrt (α (position j).castSucc.castSucc)
  have z : 0 < Z := Real.sqrt_pos.mpr (zero_lt_one.trans_le a)
  have l := mul_pos light_pos d.length
  have w : MeasurableSet (Gross.region H (SI.light*Λ)) := by
    rw [Gross.region,Dilation.scaled_region l]
    exact me.preimage (show Continuous (Dilation.back (SI.light*Λ)) by
      unfold Dilation.back; fun_prop).measurable
  have i := Gross.initial_pos vol j
  rw [AllContacts,r.residents_at_zero h.preserved obs w (physical_region d.length sh) j g,
    r.launch_population h.preserved me sh,← ENNReal.ofReal_mul' (mul_pos (pow_pos l 3) i).le]
  have : IsFiniteMeasure R := g.finite
  rw [← ENNReal.ofReal_toReal (measure_ne_top R (reaching U (SI.light*Λ)))]
  apply ENNReal.ofReal_le_ofReal
  let ρ := L₀ / (Z * (SI.light*Λ))
  have m : 0 < ρ := div_pos p (mul_pos z l)
  have w₀ : L₀ ≤ Z * (SI.light*Λ * ρ) := by
    rw [← mul_assoc,mul_div_cancel₀ _ (mul_pos z l).ne']
  refine (measured h f.geom o obs g u s q₀ a m w₀ c).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (f.thin _ ⟨mul_nonneg (by norm_num) m.le,t₀⟩) (pow_pos l 3).le)
    (density_nonneg b _)).trans_eq ?_
  change (SI.light*Λ)^3 * (M₀ * (3*ρ)) * density b (position j) =
    coefficient b j H M₀ L₀ / (Z * (SI.light*Λ)) * _
  unfold coefficient ρ
  field_simp

end Rapid

end Magnetic

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
