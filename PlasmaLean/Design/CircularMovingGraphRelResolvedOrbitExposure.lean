/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitTransit

/-! # A magnetic approach bound linear in exposure, including all kinetic births -/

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

variable {σ M₀ : ℝ}

/-- The trial horizon is σ times the transit time ℓ/V. Only σ occurs
in the argument of the exponential in arm. Entry and occupation count
the entire pulse and include the positive source, even for a short trial. -/
theorem transit_bound (h : Measured r y K C) (g : Geometry k v ε U)
    (o : expand Λ k.Ω ⊆ shieldInner v W w Λ)
    (obs : ObservationDomain v W w Λ A D)
    (law : Controlled D r.system i R) (a : α i.castSucc.castSucc = 0)
    (m : Radius x i P) (p : 0 ≤ P) (q : 0 < V) (sv : Speed i P V) (s : 0 < σ)
    (price : ∀ u ∈ Icc (0:ℝ) (1/2), volume.real (k.strip u) ≤ M₀*u)
    (n : k.arm i P σ / (SI.light*Λ) < k.δ)
    (t : k.arm i P σ / (SI.light*Λ) ≤ 1/2) :
    R (reaching U (SI.light*Λ)) ≤ ENNReal.ofReal
      ((SI.light*Λ)^2 * M₀ * k.arm i P σ * exposure b i V σ (SI.light*Λ)) := by
  have l := mul_pos light_pos d.length
  have δ := div_pos (mul_pos s l) q
  have z := k.arm_eq i P σ l q
  have u := all_contacts h g o obs law a m p q.le sv δ (z.trans_lt n)
  rw [z] at u
  refine u.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← cost_eq]
  apply mul_le_mul_of_nonneg_right _ (cost_nonneg b i δ)
  refine (mul_le_mul_of_nonneg_left
    (price _ ⟨div_nonneg (k.arm_nonneg i p s) l.le,t⟩) (pow_nonneg l.le 3)).trans_eq ?_
  generalize h : SI.light*Λ = ℓ at l ⊢
  field_simp

/-- Fraction of the initial enclosed inventory, counting every particle
that touches the surface from either side at any point in its lifetime. -/
def share (b : Family J x (Spatial.chargeUnit ε) M 10) (j : PulseSpecies)
    (H : Set Space) (M₀ arm V σ ℓ : ℝ) :=
  M₀ * arm / ℓ * exposure b (position j) V σ ℓ / Gross.initial H j

variable {j : PulseSpecies}

theorem transit_relative (h : Measured r y K C) (g : Geometry k v ε U)
    (o : expand Λ k.Ω ⊆ shieldInner v W w Λ)
    (obs : ObservationDomain v W w Λ A D)
    (law : Controlled D r.system (position j) R)
    (a : α (position j).castSucc.castSucc = 0)
    (m : Radius x (position j) P) (p : 0 ≤ P) (q : 0 < V)
    (sv : Speed (position j) P V) (s : 0 < σ)
    (price : ∀ u ∈ Icc (0:ℝ) (1/2), volume.real (k.strip u) ≤ M₀*u)
    (n : k.arm (position j) P σ / (SI.light*Λ) < k.δ)
    (t : k.arm (position j) P σ / (SI.light*Λ) ≤ 1/2)
    (me : MeasurableSet H) (vol : 0 < volume.real H)
    (sh : expand Λ H ⊆ shieldInner v W w Λ) :
    R (reaching U (SI.light*Λ)) ≤
      ENNReal.ofReal (share b j H M₀ (k.arm (position j) P σ) V σ (SI.light*Λ)) *
      R (Crossing.residents (Gross.region H (SI.light*Λ)) 0) := by
  have l := mul_pos light_pos d.length
  have w : MeasurableSet (Gross.region H (SI.light*Λ)) := by
    rw [Gross.region,Dilation.scaled_region l]
    exact me.preimage (show Continuous (Dilation.back (SI.light*Λ)) by
      unfold Dilation.back; fun_prop).measurable
  have i := Gross.initial_pos vol j
  rw [r.residents_at_zero h.preserved obs w (physical_region d.length sh) j law.toProcess,
    r.launch_population h.preserved me sh,← ENNReal.ofReal_mul' (mul_pos (pow_pos l 3) i).le]
  refine (transit_bound h g o obs law a m p q sv s price n t).trans_eq ?_
  congr 1
  unfold share
  generalize h : SI.light*Λ = ℓ at l ⊢
  field_simp

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
