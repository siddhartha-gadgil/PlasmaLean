/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLongMeasure

/-! # One area constant before choosing the exposure threshold -/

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

namespace Passage.Rice.Wait


theorem roof (b : Family J x (Spatial.chargeUnit ε) M 10)
    {R₁ Z₁ : ℝ → ℝ → ℝ} (z : EmbeddedTorus R₁ Z₁)
    (f : Surface k v ε W (Set.range (Forms.torusMap R₁ Z₁)) M₀) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ w : ℝ, ∀ᶠ Λ in atTop,
      Encounter.RoofAt b W R₁ Z₁ w Λ C₀ := by
  obtain ⟨m⟩ := mask_exists k f.geom.compact
  obtain ⟨T,h⟩ := Rapid.bounds m f.smooth f.geom.compact
  let L (i : Fin 4) := max 1 (Rapid.threshold T (radius b i) i)
  have budget : ∀ᶠ C₀ : ℝ in atTop, ∀ i : Fin 4,
      2*108*M₀*L i*Rapid.density b i ≤ C₀ ∧
        2*unitFlux x (Forms.torusMap R₁ Z₁) i ≤ C₀ := by
    apply eventually_all.mpr
    exact fun _ => (eventually_ge_atTop _).and (eventually_ge_atTop _)
  have q : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  have cost : ∀ᶠ Λ : ℝ in atTop, ∀ i,
      20*L i < k.δ*(SI.light*Λ) ∧ 12*L i ≤ SI.light*Λ := by
    apply eventually_all.mpr
    exact fun i => ((q.const_mul_atTop k.positive).eventually (eventually_gt_atTop _)).and
      (q.eventually (eventually_ge_atTop _))
  filter_upwards [budget] with C₀ j₀
  intro w
  filter_upwards [cost,q.eventually (eventually_ge_atTop 1),f.safe w] with Λ l g u
  intro L' F K C A D S y hi α d r Q h₀ obs h₁ k₀ r₀ i
  have p₀ := mul_pos light_pos d.length
  have e : IsOpen (Gross.region (PhaseData.core R₁ Z₁) (SI.light*Λ)) :=
    (Homeomorph.smulOfNeZero (SI.light*Λ) p₀.ne' : Space ≃ₜ Space).isOpenMap _
      (z.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _)
  have j := k₀.data i e.measurableSet
  constructor
  · rw [k₀.mark_traffic h₀.preserved z r₀ i e.measurableSet]
    exact mul_le_mul_of_nonneg_right (j₀ i).2 (sq_nonneg _)
  intro a ha ha₁
  let t := α i.castSucc.castSucc
  have pt : 0 < t := pos_of_mul_pos_left (zero_lt_one.trans_le ha₁) ha.1.le
  have v₀ : 1 ≤ Real.sqrt (t*a) := Real.one_le_sqrt.mpr ha₁
  have n : Real.sqrt (t*a) ^ 2 = t*a := Real.sq_sqrt (zero_le_one.trans ha₁)
  have b₀ : Real.sqrt (t*a) ^ 2 ≤ t := by rw [n]; exact mul_le_of_le_one_right pt.le ha.2
  have m₀ : Real.sqrt (t*a) ^ 2 / t = a := by rw [n]; field_simp
  let U₀ := 108 * M₀ * L i * Rapid.density b i
  apply le_trans (j.majorant a (U₀ / Real.sqrt (t*a) * (SI.light*Λ)^2) ?_)
  · rw [show 2 * (U₀ / Real.sqrt (t*a) * (SI.light*Λ)^2) =
        (2*108*M₀*L i*Rapid.density b i)*(SI.light*Λ)^2 / Real.sqrt (t*a) by
          unfold U₀; ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (j₀ i).1
      (sq_nonneg _)) (Real.sqrt_nonneg _)
  intro σ
  have z₀ := majorant h₀ f u obs (h₁ i).toProcess (radius_spec h₀ i) h
    v₀ b₀ (zero_lt_one.trans_le (le_max_left _ _)) (le_max_right _ _) g (l i).1 (l i).2
    (boundary p₀ (component_frontier z.periodicTorus.isCompact_range_torusMap.isClosed _))
    (k₀.good i) σ
  rw [show Real.sqrt (t*a) ^ 2 / α i.castSucc.castSucc = a from m₀] at z₀
  exact z₀

end Passage.Rice.Wait
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
