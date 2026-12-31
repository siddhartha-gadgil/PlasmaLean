/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetPairContinuity

/-! # Finite and infinite tritium and fast-helium exposure limits -/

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
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open Onset.Exposure Spectral

def exposures (a b : ℝ≥0∞) (i : Fin 6) : ℝ≥0∞ :=
  if i = 1 then a else if i = 4 then b else 0

def exposurePair (a b : ℝ≥0∞) : Spectrum where
  k i := (exposures a b i).toReal
  lost := {i | exposures a b i = ⊤}
  pos _ := ENNReal.toReal_nonneg
  zero i e := by change exposures a b i = ⊤ at e; simp [e]

/-- Either channel may have infinite exposure, independently. -/
def extended (r : Physical d L hi α K) (a b : ℝ≥0∞) :=
  responseAt r (exposurePair a b)

theorem transition_limit (r : Physical d L hi α K) (hL : b.Q ≤ L)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {f g : ι → ℝ}
    {u v : ℝ≥0∞} (p : Tendsto (fun i => ENNReal.ofReal (f i)) l (𝓝 u))
    (q : Tendsto (fun i => ENNReal.ofReal (g i)) l (𝓝 v)) :
    Tendsto (fun i => transition r (f i) (g i)) l (𝓝 (extended r u v)) := by
  have w (j : Fin 6) :
      Tendsto (fun i => ENNReal.ofReal ((pairSpectrum (f i) (g i)).k j)) l
        (𝓝 (exposures u v j)) := by
    by_cases a : j = 1
    · simpa [a,pairSpectrum,Spectrum.finite,exposures,ENNReal.ofReal_max] using p
    by_cases c : j = 4
    · simpa [c,pairSpectrum,Spectrum.finite,exposures,ENNReal.ofReal_max] using q
    simp [a,c,pairSpectrum,Spectrum.finite,exposures]
    exact tendsto_const_nhds
  apply pair_continuous r hL (fun i => pairSpectrum (f i) (g i)) (fun i => rfl)
  · intro j k
    refine ((ENNReal.tendsto_toReal (show exposures u v j ≠ ⊤ from k)).comp
      (w j)).congr' ?_
    exact Eventually.of_forall (fun i => ENNReal.toReal_ofReal ((pairSpectrum _ _).pos _))
  intro j k
  change exposures u v j = ⊤ at k
  apply ENNReal.tendsto_ofReal_nhds_top.mp
  rw [← k]
  exact w j

theorem regular_limit {ι : Type*} {f : Filter ι} [f.IsCountablyGenerated]
    {A : ι → Fin 6 → ℝ} {R T : ι → ℝ} {p q : ℝ≥0∞}
    (r₀ : Physical d L hi a K₀) (m : b.Q ≤ L)
    (r : ∀ i, Physical d L hi (A i) (R i)) (h : ∀ i j, 0 ≤ A i j)
    (pos : ∀ᶠ i in f, 0 < T i)
    (small : Tendsto (fun i => (1+A i 0+A i 2)*T i) f (𝓝 0))
    (ht : Tendsto (fun i => ENNReal.ofReal (A i 1*T i)) f (𝓝 p))
    (ha : Tendsto (fun i => ENNReal.ofReal (A i 4*T i)) f (𝓝 q)) :
    Tendsto (fun i => (T i^2)⁻¹ • regular (r i) (T i)) f (𝓝 (extended r₀ p q)) := by
  have e : Tendsto (fun i => (T i^2)⁻¹ • regular (r i) (T i) -
      transition r₀ (A i 1*T i) (A i 4*T i)) f (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η y
    obtain ⟨c,j,u⟩ := transition_law r₀ m (half_pos y)
    filter_upwards [pos,small.eventually (gt_mem_nhds j.1)] with i p k
    rw [dist_zero_right]
    exact (u _ (h i) (r i) _ p k.le).trans_lt (half_lt_self y)
  simpa only [sub_add_cancel,zero_add] using e.add (transition_limit r₀ m ht ha)

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
