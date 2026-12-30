/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticFraction

/-! # First-contact fractions on arbitrary protected surfaces -/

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


theorem relative (h : Measured r y K C) (f : Geometry k v ε U)
    (s : Smooth k) (o : expand Λ k.Ω ⊆ shieldInner v W w Λ)
    (obs : ObservationDomain v W w Λ A D)
    (g : Gross.Tree.Kinetic.Process D r.system (position j) R)
    (u : Support b (position j) P) (v₀ : 0 ≤ V) (v₁ : Speed (position j) P V)
    (n : Window k (position j) (SI.light*Λ) P (L₀/(SI.light*Λ)))
    (a : 0 ≤ α (position j).castSucc.castSucc)
    (price : volume.real (k.strip (3*(L₀/(SI.light*Λ)))) ≤ M₀ * (3*(L₀/(SI.light*Λ))))
    (me : MeasurableSet H) (vol : 0 < volume.real H)
    (sh : expand Λ H ⊆ shieldInner v W w Λ) :
    AllContacts R U H (SI.light*Λ)
      (fractionBound b k j H P V M₀ L₀ (α (position j).castSucc.castSucc) (SI.light*Λ)) := by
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
  refine (measured_contacts h f s o obs g u v₀ v₁ n a).trans ?_
  rw [← fraction_eq b k j P V M₀ L₀ _ l vol]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left price (pow_pos l 3).le)
    (burden_nonneg b k _ l u.positive.le v₀ n.1 a)

end Magnetic

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
