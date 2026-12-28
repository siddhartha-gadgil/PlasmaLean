/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakChargedSections

/-! # A common full-measure set of offsets for countably many sampling times -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Sections

variable {T t u h b M Z z : ℝ}


open PlanarResponse.Opening

variable {τ β c ε P₀ R₀ N Q L C Λ tol : ℝ}
    {w : Device τ β} {X : Rel.Kernel.Zone w.a c 1} {Y : Rel.Kernel.Zone w.a c 0.9}
    {par : Parameters} {s : Sensors} {angle : Fin 6 → ℝ → ℝ}
    {W : Set Space}
    {r : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s angle W C Λ tol}

open Spatial

open Stability.Peak MeteredRun Flights GraphMetric.Dilation
variable {κ : ℝ≥0} {ρ A : ℝ}



/-- The offset set can depend on the countable sampling schedule.
The derivative identity also holds almost everywhere in time on each
one of these offsets. -/
def OffsetReadings (r : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s angle W C Λ tol)
    (η : ℝ) : Prop :=
  ∀ T : Set ℝ, T.Countable → ∀ᵐ z ∂volume.restrict (Ioo (-SI.light) SI.light),
    (∀ t ∈ Icc (0:ℝ) 10, sharpFlux r t z = charge r z t) ∧
    (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), sectionCurrent r z t = amperes r t z ∧
      HasDerivAt (fun u => sharpFlux r u z) (-amperes r t z) t) ∧
    ∀ t ∈ T, t ∈ Icc (0:ℝ) 10 →
      instantCurrent r z t = amperes r t z ∧
      |instantCurrent r z t| < η * |linkedSI w ε Λ| ∧
      Tendsto (Offset.mean (amperes r t) z) (𝓝[>] 0) (𝓝 (instantCurrent r z t))

theorem TimeControl.typical {η : ℝ} (q : TimeControl r M) (he : 0 < ε) (pl : 0 < Λ)
    (read : PeakReadings r η) : OffsetReadings r η := by
  intro T count
  obtain ⟨I,_,less,sharp,kin,_⟩ := read
  have common : ∀ᵐ z ∂volume.restrict (Ioo (-SI.light) SI.light),
      ∀ t ∈ T, t ∈ Icc (0:ℝ) 10 →
        instantCurrent r z t = amperes r t z ∧
        |instantCurrent r z t| < η * |linkedSI w ε Λ| ∧
        Tendsto (Offset.mean (amperes r t) z) (𝓝[>] 0) (𝓝 (instantCurrent r z t)) := by
    apply (ae_ball_iff count).mpr
    intro t _
    by_cases ht : t ∈ Icc (0:ℝ) 10
    · filter_upwards [ae_restrict_of_ae (instant_ae (r:=r) he pl ht),kin t ht] with z a k _
      exact ⟨a.1,by rw [a.1]; exact k.trans_lt less,a.2⟩
    exact ae_of_all _ (fun _ h => (ht h).elim)
  filter_upwards [common,q.recovery,ae_restrict_mem measurableSet_Ioo] with z h k hz
  refine ⟨k.1,?_,h⟩
  filter_upwards [k.2,(sharp z hz).1.derivative] with t e d
  exact ⟨e,by rwa [← e]⟩

end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
