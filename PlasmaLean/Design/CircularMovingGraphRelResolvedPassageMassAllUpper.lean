/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassAllBound

/-! # A simultaneous absolute upper bound on all four post-launch contact counts -/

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

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

variable {B : Space → Space} {k : Collar B} {U : Set Space}
    {t K C M₀ L₀ : ℝ} {R : Measure Book} {r : Measurement d}

/-- All species use a single coefficient. Both the coefficient and
the lower threshold on length precede the choice of scattering rates.
The bound counts histories including thermal helium after birth. -/
theorem upper_all (s : Surface k v ε W U M₀) (b : Family J x (Spatial.chargeUnit ε) M 10) :
    ∃ Z > (0:ℝ), ∀ w : ℝ, ∀ᶠ Λ in atTop,
      ∀ {L F K C : ℝ} {A D : Set Space} {S : ℝ → Ray.MatrixField}
        {y : Zone v.a c 0.9} {hi : Rel.Collision.A+7000 ≤ F} {α : Fin 6 → ℝ}
        {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
        {r : Measurement d}, Measured r y K C → ObservationDomain v W w Λ A D →
          ∀ {i : Fin 4} {R : Measure Book}, Gross.Tree.Kinetic.Process D r.system i R →
            0 ≤ α i.castSucc.castSucc →
              R.real (reaching U (SI.light*Λ)) ≤
                Z / Real.sqrt (max 1 (α i.castSucc.castSucc)) * (SI.light*Λ)^2 := by
  choose L₀ p u using fun i : Fin 4 =>
    Rapid.probes s i (max 0 (radius b i)) (le_max_left _ _)
  obtain ⟨Z,h⟩ := (finite_range (fun i => rateCost b k i M₀ (L₀ i))).bddAbove
  refine ⟨max 1 Z,one_pos.trans_le (le_max_left _ _),?_⟩
  intro w
  have l : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  have q : ∀ᶠ Λ in atTop, ∀ i : Fin 4, Rapid.Fits k (L₀ i) (SI.light*Λ) :=
    eventually_all.mpr fun i => Rapid.eventually_fits k (L₀ i)
  filter_upwards [s.ready w b,l.eventually (eventually_ge_atTop 1),q] with Λ a j f
  intro L F K C A D S y hi α d r m obs i R g z
  have v₁ : Rapid.Ready k i (radius b i) (L₀ i) := by
    have u₀ : Rapid.Ready k i (max 0 (radius b i)) (L₀ i) := u i
    rw [max_eq_right (radius_spec m i).positive.le] at u₀
    exact @u₀
  have v₂ : rateCost b k i M₀ (L₀ i) ≤ max 1 Z :=
    (show rateCost b k i M₀ (L₀ i) ≤ Z from h (mem_range_self i)).trans (le_max_right _ _)
  exact (upper a m obs g j z (p i) (f i) v₁).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right v₂ (Real.sqrt_nonneg _))
      (sq_nonneg _))

end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
