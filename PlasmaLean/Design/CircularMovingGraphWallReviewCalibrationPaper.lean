/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationExtension
public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationBulk
public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationMaterial

/-! # A single calibration for the actual fields, material paths and shape estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : VectorModes} {H : Space → Space}
    {v : TraceVacuum l j (evaluated A) (evaluated M) (evaluated G) (evaluated F)} (u : WallData v H μ p q b i o U J D W Ψ C)

include u

/-- Both calibration identities and the uniform bulk estimate with a common
threshold for general orientations, including arbitrary material slip. -/
theorem calibration :
    ∃ η₀ ∈ Ioo (0:ℝ) 1, ∃ h₁ ∈ Ioc (0:ℝ) (min 1 η₀), ∃ C₁ > (0:ℝ),
      ∀ {V : Space → Space} {Φ : Space ≃ₜ Space} {h : ℝ},
      Chart W V Φ → tsupport V ⊆ W → Size V h →
      (h ≤ η₀ → (actual u).Exact Φ V μ p q) ∧
      (h ≤ η₀ → ∀ γ > (1:ℝ), ∀ {T S : Space ≃ₜ Space} {Z : Space → Space},
      Motion (core v.R v.z) T → Motion (ring₁ v) S →
      NullFlux (core v.R v.z) (pushField T v.F - v.F) →
      NullFlux (ring₁ v) (pushField S v.G - v.G) →
      NullFlux (ring₂ v W) Z →
      Mass (core v.R v.z) γ (density T) ∧ Mass (ring₁ v) γ (density S) ∧
      MaterialLaw (core v.R v.z) v.F T Φ ∧ MaterialLaw (ring₁ v) v.G S Φ ∧
      ∃ t : Trial v W γ, t.X = pushField T v.F - v.F ∧ t.Y = pushField S v.G - v.G ∧
        t.Z = Z ∧ t.n = density T ∧ t.m = density S ∧
        t.changeEnergy H V μ p q =
          (actual u).discrepancy Φ t + t.internal V μ p q - (actual u).changeOfRegion Φ μ p q) ∧
      (h ≤ h₁ → ∀ γ : ℝ, ∀ t : Trial v W γ,
        |(actual u).discrepancy Φ t - t.field H V| ≤ C₁*(h*t.field H V + h^3)) := by
  obtain ⟨r,pr,s,ps,c,pc,g⟩ := (actual u).shapeerror u
  obtain ⟨t,pt,m⟩ := (actual u).material u
  refine ⟨min r t,⟨lt_min pr.1 pt.1,(min_le_left _ _).trans_lt pr.2⟩,min s t,
    ⟨lt_min ps.1 pt.1,le_min ((min_le_left _ _).trans (le_min_iff.mp ps.2).1)
      (le_min ((min_le_left _ _).trans (le_min_iff.mp ps.2).2) (min_le_right _ _))⟩,c,pc,?_⟩
  intro V Φ h e k y
  exact ⟨fun z => (g e k y).1 (le_min_iff.mp z).1,
    fun z => m e k y (le_min_iff.mp z).2,fun z => (g e k y).2 (le_min_iff.mp z).1⟩

open Geometry

/-- The pressure-volume error uses the same extension as the preceding identity. -/
theorem curvexp (d : Custom.Bands Ψ i o W) :
    ∃ η ∈ Ioo (0:ℝ) (min d.first.width d.second.width), ∃ C₁ > (0:ℝ),
      ∀ {f g : Label} {t : ℝ}, Continuous f → i.Descends f →
      Continuous g → o.Descends g → (∀ p, |f p| ≤ t) → (∀ p, |g p| ≤ t) → t ≤ η →
      |(actual u).volume μ p q (core v.R v.z) (core v.S v.w) -
        (actual u).volume μ p q (body (core v.R v.z) d.first f) (body (core v.S v.w) d.second g) -
        (curvature Ψ i f v.F v.G + curvature Ψ o g v.G (H+v.correction.Y))| ≤
      C₁*t*(weightedRow i f f + weightedRow o g g) :=
  (actual u).curvexp u d

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
