/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteMaxwellCovariance

/-! # The physical Maxwell equations for every diluted pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace DiluteMaxwell

open Bath.Burn.Rel.Einstein Grey

open Fields.QSRank Discrepancy.Rays.Maxwell
open scoped Interval

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {pr : Rel.Kernel.Preparation} {a c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone pr c 1} {y : Rel.Kernel.Zone pr c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open MeteredRun
open MaxwellGroup Discrepancy.Rays.Maxwell.Actual


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

/-- Source and field transformations for a pulse selected at effective
permittivity ε₀/a². The resulting law uses ε₀ and the actual SI light speed.
It is local to the vessel, includes the winding background there, and places
no trace requirement on the coils or the plasma sheets. -/
theorem laws (ha : 0 < a) (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (r : MeteredRun v H x y (Gyro.epsVac/a^2) P P₀ R N Q L s rate W C Λ tol) :
    Equations a r := by
  have he := Gyro.eps_pos
  have hl := light_pos
  let ε := Gyro.epsVac/a^2
  have p : 0 < ε := by unfold ε; positivity
  have e : magneticUnit ε / a^2 * SI.light = electricUnit ε / a^2 := by
    unfold magneticUnit
    field_simp
  refine ⟨covariance (k := electricUnit ε/a^2) ha (model_ampere w r) ?_,
    covariance (k := magneticUnit ε/a^2) ha (model_faraday w r) ?_,
    electrical ha w.wall.op r,no_poles ha w r⟩
  · intro u hu
    filter_upwards [fields_at ha r hu] with z hz k
    obtain ⟨g,h⟩ := hz k
    refine ⟨g,?_,?_⟩
    · simp only [Pi.smul_apply,h,smul_smul]
      rw [show SI.light^2 * (magneticUnit ε/a^2) = (electricUnit ε/a^2)*SI.light by
        rw [← e]; ring]
    simp only [Pi.smul_apply,current_at ha p r,smul_smul]
    congr 1
    unfold ε
    field_simp
  intro u hu
  filter_upwards [fields_at ha r hu] with z hz k
  obtain ⟨g,h⟩ := hz k
  refine ⟨h,?_,by simp⟩
  simp only [Pi.neg_apply,g,e,smul_neg]
  rfl

end DiluteMaxwell
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
