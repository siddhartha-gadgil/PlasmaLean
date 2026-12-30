/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticRapidPrice

/-! # Selecting fixed constants for all species and rates -/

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


/-- Analytic input needed only for the high-scattering part of the estimate. -/
def Probes (k : Collar B) :=
  ∀ i P, 0 ≤ P → ∃ L₀ > (0:ℝ), Ready k i P L₀

/-- All choices here precede the scattering coefficients and the length scale. -/
structure Budget (b : Family J x (Spatial.chargeUnit ε) M 10)
    (k : Collar B) (W U H : Set Space) (M₀ Z : ℝ) : Prop where
  geom : Surface k v ε W U M₀
  width : ∀ j, ∃ L₀ > (0:ℝ), price b k j H M₀ L₀ ≤ Z ∧
    (Support b (position j) (radius b (position j)) →
      Ready k (position j) (radius b (position j)) L₀)

theorem plan (k : Collar B) (b : Family J x (Spatial.chargeUnit ε) M 10) (H : Set Space)
    (s : Surface k v ε W U M₀) (p : Probes k) :
    ∃ Z > (0:ℝ), Budget b k W U H M₀ Z := by
  have m (j : PulseSpecies) : ∃ L₀ > (0:ℝ),
      Support b (position j) (radius b (position j)) →
        Ready k (position j) (radius b (position j)) L₀ := by
    by_cases h : Support b (position j) (radius b (position j))
    · obtain ⟨L,q,f⟩ := p _ _ h.positive.le
      exact ⟨L,q,fun _ => f⟩
    exact ⟨1,one_pos,fun a => (h a).elim⟩
  choose L q f using m
  let u := fun j => price b k j H M₀ (L j)
  refine ⟨max 1 (max (u .deuterium) (max (u .tritium) (u .electron))),
    zero_lt_one.trans_le (le_max_left _ _),s,?_⟩
  intro j
  refine ⟨L j,q j,?_,f j⟩
  apply le_trans _ (le_max_right _ _)
  cases j
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  exact (le_max_right _ _).trans (le_max_right _ _)

theorem eventually_fits (k : Collar B) (L₀ : ℝ) :
    ∀ᶠ Λ in atTop, Fits k L₀ (SI.light*Λ) := by
  have j : Tendsto (fun Λ : ℝ => L₀/(SI.light*Λ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop light_pos)
  filter_upwards [j.eventually (gt_mem_nhds (div_pos k.positive (by norm_num : (0:ℝ) < 10))),
    j.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/6))] with Λ b f
  exact ⟨by linarith only [b],by linarith only [f]⟩

end Rapid

end Magnetic

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
