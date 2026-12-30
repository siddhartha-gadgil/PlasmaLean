/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitDistance

/-! # Before the choice of measured pulse, a metric orbit window for every species -/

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

variable {m : Collar B} {j : PulseSpecies} {ℓ H M₁ M₂ : ℝ}

structure GyroFit (k m : Collar B) (v : Device τ β) (W : Set Space) (ε w Λ : ℝ)
    (j : PulseSpecies) (H M₁ M₂ : ℝ) : Prop where
  first : Tracks k (firstMark v)
  second : Tracks m (secondMark v)
  fitted : PairFit k m v W ε w Λ (position j) (momentumRadius j)
    (gyroOffset j / H / (SI.light*Λ)) M₁ M₂

theorem gyro_fit (v : Device τ β) (p : 0 < ε) (q : 0 < H) (a : Floor v ε H) :
    ∃ k m : Collar (supportField v ε), ∃ η > (0:ℝ), ∃ M₁ > (0:ℝ), ∃ M₂ > (0:ℝ),
      ∀ W ⊆ thickening η (faces v), ∀ w, ∀ᶠ Λ in atTop, ∀ j,
        GyroFit k m v W ε w Λ j H M₁ M₂ := by
  obtain ⟨k,u,t₁,f₁⟩ := metric_mark p v.pair.one v.pair.first q
    (fun x j => a x (Or.inl j))
  obtain ⟨m,z,t₂,f₂⟩ := metric_mark p v.pair.two v.pair.second q
    (fun x j => a x (Or.inr j))
  obtain ⟨r,h,M₁,p₁,e⟩ := u.fit
  obtain ⟨d,g,M₂,p₂,f⟩ := z.fit
  refine ⟨k,m,min r d,lt_min h g,M₁,p₁,M₂,p₂,?_⟩
  intro W s w
  have each (j : PulseSpecies) : ∀ᶠ Λ in atTop, GyroFit k m v W ε w Λ j H M₁ M₂ := by
    filter_upwards [e W (s.trans (thickening_mono (min_le_left _ _) _)) (position j)
        _ (momentum_pos j).le _ (offset_fits q t₁ j) w,
      f W (s.trans (thickening_mono (min_le_right _ _) _)) (position j)
        _ (momentum_pos j).le _ (offset_fits q t₂ j) w] with Λ x y
    exact ⟨f₁,f₂,x,y⟩
  filter_upwards [each .deuterium,each .tritium,each .electron] with Λ x y z j
  cases j
  · exact x
  · exact y
  · exact z

/-- A physical distance and a relative contact budget on the same
history law. The field threshold H is in tesla. -/
theorem GyroFit.metric (f : GyroFit k m v W ε w Λ j H M₁ M₂)
    (h : Measured r y K C) (obs : ObservationDomain v W w Λ A D)
    (a : α (position j).castSucc.castSucc = 0) (g : Controlled D r.system (position j) R) :
    let ℓ := SI.light*Λ
    let L := gyroOffset j / H
    Visitors k m v j ℓ (L/ℓ) M₁ M₂ R ∧
      ∀ᵐ z ∂R, Near (firstMark v) ℓ L z ∧ Near (secondMark v) ℓ L z := by
  have b := f.fitted.visitors h obs a (momentum_radius x j) g
  refine ⟨b,?_⟩
  filter_upwards [b.inner.confined,b.outer.confined] with z u t
  exact ⟨f.first.near (mul_pos light_pos d.length) u,
    f.second.near (mul_pos light_pos d.length) t⟩

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
