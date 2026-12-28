/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionDisplacement
public import PlasmaLean.Design.CircularMovingGraphRelPopulationUniform

/-! # Population error constants uniform in the amplitude selection -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


open scoped NNReal

variable {τ b h ρ Λ U ε δ : ℝ} {κ : ℝ≥0}

/-- The population comparison at a single physical scale, with an
explicit coefficient chosen independently of the two compared runs. -/
def PopulationAt (v : TraceVacuum l j A₀ B₀ D₀ E₀) (U Λ : ℝ) : Prop :=
    ∀ {a : Rel.Kernel.Preparation} {c : ℝ} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
      {H H' : Space → Space} {P P' : Parameters} {s s' : Sensors} {W W' : Set Space}
      {ε P₀ R N Q L C tol ε' P₀' R' N' Q' L' C' alt : ℝ} {rate rate' : Fin 6 → ℝ → ℝ}
      (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
      (u : MeteredRun v H' x y ε' P' P₀' R' N' Q' L' s' rate' W' C' Λ alt),
      Sample.Singular L rate → Sample.Singular L' rate' → ∀ t ∈ Icc (0:ℝ) 10,
        0 < particlesAt r t ∧ particlesAt r t = particlesAt u t ∧
        fractionGap r u t ≤ U / (SI.light*Λ)

theorem population_of_eventually (pu : 0 < U)
    (h : ∀ᶠ Λ : ℝ in atTop, PopulationAt v U Λ) : UniformPopulation v :=
  ⟨U,pu,(eventually_gt_atTop _).and h⟩

/-- Every core contains the same ball in reference coordinates. -/
def countFloor (ρ : ℝ) := 2 * volume.real (ball (Axis.circle 0) (ρ/2))

theorem countFloor_pos (pρ : 0 < ρ) : 0 < countFloor ρ := by
  have h := isOpen_ball.measure_pos volume
    (show (ball (Axis.circle 0) (ρ/2)).Nonempty from ⟨_,mem_ball_self (half_pos pρ)⟩)
  exact mul_pos (by norm_num) (ENNReal.toReal_pos h.ne' measure_ball_lt_top.ne)

theorem Shape.count (d : Device τ b) (pρ : 0 < ρ) (sh : Shape κ ρ d.v d.H) :
    countFloor ρ ≤ referenceCount d.v := by
  have sub := ball_subset_closedBall.trans (sh.inner_ball d.wall pρ)
  have m := measureReal_mono (μ := volume) sub
    (measure_mono subset_closure |>.trans_lt d.v.dom.ci.measure_lt_top).ne
  have n := measureReal_mono (μ := volume) (sub.trans d.v.dom.nested)
    (measure_mono subset_closure |>.trans_lt d.v.dom.co.measure_lt_top).ne
  unfold countFloor referenceCount
  linarith

/-- Only the reference cover and clearance enter the constant, so it
remains bounded even when the prescribed winding ratio tends to zero. -/
theorem Shape.population (d : Device τ b) (pρ : 0 < ρ) (sh : Shape κ ρ d.v d.H)
    (hl : 26 ≤ Λ) :
    PopulationAt d.v (4*twoFaceCost κ/countFloor ρ) Λ := by
  intro a c x y H H' P P' s s' W W' ε P₀ R N Q L C tol ε' P₀' R' N' Q' L' C' alt
    rate rate' r u sg sg' t ht
  have pl : 0 < Λ := by linarith
  obtain ⟨pos,e,b⟩ := compare_relative r u sg sg' pl ⟨_,d.wall.pressure.2.1⟩ (sh.collar hl) ht
  refine ⟨pos,e,b.trans (div_le_div_of_nonneg_right ?_ (mul_pos light_pos pl).le)⟩
  exact div_le_div_of_nonneg_left (mul_pos (by norm_num) (twoFaceCost_pos κ)).le
    (countFloor_pos pρ) (sh.count d pρ)

/-- A sufficient amplitude threshold in terms of the selected geometry.
The chosen magnetic amplitude is dimensionless. -/
def threshold (τ ε δ h ρ : ℝ) (κ : ℝ≥0) :=
  max (τ / δ) ((carrierSI * twoFaceCost κ * magneticUnit ε)/(δ*h)) /
    (2*π*ρ*ρ / pulsePermeability)

theorem Shape.tuned (d : Device τ b) (pt : 0 < τ) (pr : 0 < ρ)
    (sh : Shape κ ρ d.v d.H) (ph : 0 < h) (he : 0 < ε) (pδ : 0 < δ)
    (large : threshold τ ε δ h ρ κ < d.l)
    (band : ∀ᶠ Λ : ℝ in atTop, Ready d.v d.W h Λ ∧ CollarBound d.v (twoFaceCost κ) Λ ∧
      DiskBand d.v h (SI.light*Λ)) : ∀ᶠ Λ : ℝ in atTop, RelativeDesign d h ε δ Λ := by
  have pk : 0 < 2*π*ρ*ρ / pulsePermeability := by have := pulsePermeability_pos; positivity
  unfold threshold at large
  have b := ((div_lt_iff₀ pk).mp large).trans_le
    ((mul_comm d.l _).le.trans (linked_amplitude d pr sh))
  obtain ⟨b₁,b₂⟩ := max_lt_iff.mp b
  have nz := abs_pos.mp ((div_pos pt pδ).trans b₁)
  have low := (div_lt_iff₀ pδ).mp b₁
  rw [mul_comm] at low
  have small : ratio ε (twoFaceCost κ) h (linked d.v d.H pulsePermeability) < δ := by
    rw [ratio,div_lt_iff₀ (mul_pos ph (abs_pos.mpr nz))]
    exact ((div_lt_iff₀ (mul_pos pδ ph)).mp b₂).trans_eq (by ring)
  filter_upwards [band] with Λ w
  exact relative_design d he ph w.1 w.2.1 w.2.2 nz low small

theorem common_constants (pt : 0 < τ) (pb : 0 < b) :
    ∃ (a : Rel.Kernel.Preparation) (h U : ℝ), 0 < h ∧ 0 < U ∧
      ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ A : ℝ,
      ∃ d : Device τ b, d.a = a ∧ CompleteWall d.a pulsePermeability b d.v d.H ∧
        A < d.l ∧ (∀ Λ ≥ (26:ℝ), PopulationAt d.v U Λ) ∧
          ∀ᶠ Λ : ℝ in atTop, RelativeDesign d h ε δ Λ := by
  obtain ⟨a,K,r,pr,choose⟩ := high_devices pt pb
  obtain ⟨h,ph,band⟩ := uniform_band pr
  refine ⟨a,h,4*twoFaceCost K/countFloor r,ph,
    div_pos (mul_pos (by norm_num) (twoFaceCost_pos _)) (countFloor_pos pr),?_⟩
  intro ε δ he pδ A
  obtain ⟨d,ea,full,sh,big⟩ := choose (max A (threshold τ ε δ h r K))
  obtain ⟨big,large⟩ := max_lt_iff.mp big
  exact ⟨d,ea,full,big,fun _ hl => sh.population d pr hl,
    sh.tuned d pt pr ph he pδ large (band d.wall sh)⟩

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
