/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveRateMatch
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastOpeningClearing

/-! # One threshold for the measured fields and the current -/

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
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast.Wave.Release
open Onset Onset.Relaxation WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
variable {t s C H : ℝ} {Y : ℝ → RelJump.Square}

def measurement (ε : ℝ) :=
  1 + Real.sqrt (scale (electricUnit ε) readE) + Real.sqrt (scale (magneticUnit ε) readB)

theorem one_measurement (ε : ℝ) : 1 ≤ measurement ε :=
  (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
    (le_add_of_nonneg_right (Real.sqrt_nonneg _))

theorem measurement_norm (ε : ℝ) (Z : MaxwellGroup.State) {a : ℝ}
    (h : measurement ε * ‖Z‖ ≤ a) :
    ‖Z‖ ≤ a ∧ scale (electricUnit ε) readE * ‖Z‖ ^ 2 ≤ a ^ 2 ∧
      scale (magneticUnit ε) readB * ‖Z‖ ^ 2 ≤ a ^ 2 := by
  have m (x : ℝ) (p : 0 ≤ x) (q : Real.sqrt x ≤ measurement ε) :
      x * ‖Z‖ ^ 2 ≤ a ^ 2 := by
    rw [← Real.sq_sqrt p,← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_right q (norm_nonneg _)).trans h) 2
  refine ⟨(le_mul_of_one_le_left (norm_nonneg _) (one_measurement ε)).trans h,
    m _ (scale_nonneg ..) ?_,m _ (scale_nonneg ..) ?_⟩
  · exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  exact le_add_of_nonneg_left (by positivity)

/-- The free field and the matched field have the same order of error,
but the matched estimate is relative to the natural early time scale. -/
def MeasuredRate (r : Physical d L hi α K) (p : ℝ) :=
  (∫ t in (0 : ℝ)..10, ‖r.evolution.J t‖) ≤ p ∧
  ∀ t ∈ Icc (0 : ℝ) 10, Estimate r t p ∧ Approx r t p ∧
    ∀ D ⊆ cleared d t, Quiet r D t p

theorem measured_rate (h : Chamber d L hi) (f : Charged.Controlled d L hi) :
    ∃ H > (0 : ℝ), ∃ C > (0 : ℝ), ∀ η ∈ Ioc (0 : ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η ^ 2 ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), MeasuredRate r (C * η) := by
  obtain ⟨H,h,B,p,y⟩ := quantitative h f
  have z := one_measurement ε
  have j := zero_lt_one.trans_le z
  refine ⟨H,h,measurement ε * B,mul_pos j p,?_⟩
  intro η i α n u K r
  obtain ⟨a,q⟩ := y η i α n u r
  refine ⟨a.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left p.le z) i.1.le),?_⟩
  intro t m
  have v := (q t m).2
  have w := mul_le_mul_of_nonneg_left v j.le
  rw [← mul_assoc,← mul_assoc] at w
  obtain ⟨l,g,e⟩ := measurement_norm ε _ w
  obtain ⟨⟨y,k⟩,⟨b₀,s⟩⟩ := reading r n m
  refine ⟨⟨l,y,b₀,k.trans g,s.trans e⟩,?_⟩
  have o : ‖discrepancy r t‖ ≤ B * η := (duhamel r m).trans a
  have c := mul_le_mul_of_nonneg_left o j.le
  rw [← mul_assoc] at c
  obtain ⟨k,y,s⟩ := measurement_norm ε _ c
  obtain ⟨⟨a₀,b₀⟩,⟨a₁,b₁⟩⟩ := conversions r m
  have g : Approx r t (measurement ε * B * η) := ⟨k,a₀,a₁,b₀.trans y,b₁.trans s⟩
  exact ⟨g,fun _ p => g.quiet m.1 p⟩

end Fast.Wave.Release

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
