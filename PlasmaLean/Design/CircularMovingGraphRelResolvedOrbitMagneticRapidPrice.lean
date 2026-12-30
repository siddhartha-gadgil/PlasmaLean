/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticRapidOrdinary

/-! # A rate-adapted estimate with one constant on the whole half-line -/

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


/-- The two estimates meet at rate one in the chosen SI convention.
Taking their maximum keeps the same constant as the rate varies. -/
def price (b : Family J x (Spatial.chargeUnit ε) M 10) (k : Collar B)
    (j : PulseSpecies) (H : Set Space) (M₀ L₀ : ℝ) :=
  let P := radius b (position j)
  max (ordinary b k j H P SI.light M₀ (span k (position j) P)) (coefficient b j H M₀ L₀)

def Fits (k : Collar B) (L₀ ℓ : ℝ) :=
  10 * (L₀/ℓ) < k.δ ∧ 3 * (L₀/ℓ) ≤ 1/2

theorem bound (s : Magnetic.Ready k v ε W U M₀ w Λ b)
    (h : Measured r y K C) (obs : ObservationDomain v W w Λ A D)
    (g : Gross.Tree.Kinetic.Process D r.system (position j) R)
    (a : 0 ≤ α (position j).castSucc.castSucc)
    (p : 0 < L₀) (e : Support b (position j) (radius b (position j)) →
      Ready k (position j) (radius b (position j)) L₀)
    (q : 1 ≤ SI.light*Λ) (l : Fits k L₀ (SI.light*Λ))
    (me : MeasurableSet H) (vol : 0 < volume.real H)
    (sh : expand Λ H ⊆ shieldInner v W w Λ) :
    AllContacts R U H (SI.light*Λ) (price b k j H M₀ L₀ /
      (reduction (α (position j).castSucc.castSucc) * (SI.light*Λ))) := by
  have z := zero_lt_one.trans_le q
  rcases le_total (α (position j).castSucc.castSucc) 1 with t|t
  · refine (s.bound h obs g a me vol sh).mono ?_
    rw [reduction,max_eq_left t,Real.sqrt_one,one_mul]
    exact (ordinary_le _ _ _ _ _ _ _ _ q ⟨a,t⟩).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) z.le)
  have u := radius_spec h (position j)
  have m := shrinking (α (position j).castSucc.castSucc) z p
  unfold reduction at m ⊢
  rw [max_eq_right t] at m ⊢
  refine (rapid_fraction h s.surface s.safe obs g u (e u) q t p
    ((mul_le_mul_of_nonneg_left m (by norm_num)).trans_lt l.1)
    ((mul_le_mul_of_nonneg_left m (by norm_num)).trans l.2) me vol sh).mono ?_
  exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

end Rapid

end Magnetic

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
