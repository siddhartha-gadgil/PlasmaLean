/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelAxialDensity

/-! # Width, amplitude and angle in a uniform relative current estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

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


open Design.RationalStellarator

open scoped NNReal
open Flights GraphMetric.Dilation

open Sample

variable {W : Set Space}
    {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    {κ : ℝ≥0} {ρ φ w t : ℝ}

variable {τ b : ℝ} {d : Device τ b} {x₀ : Rel.Kernel.Zone d.a c 1}
    {y₀ : Rel.Kernel.Zone d.a c 0.9}
variable (r : MeteredRun d.v d.H x₀ y₀ ε P P₀ R N Q L s rate W C Λ tol)


def meridionalRead (φ w t : ℝ) :=
  (∫ z in meridionalSlab φ w, ‖densitySI r t z‖) / (2*w)

theorem central_le (he : 0 < ε) (pl : 0 < Λ) (pw : 0 < w) (ht : t ∈ Icc 0 10) :
    reading r 0 w t ≤ meridionalRead r 0 w t := by
  have e : slabAt 0 w = meridionalSlab 0 w := by
    ext z
    simp [slabAt,strip,meridionalSlab,transverse,abs_lt]
  rw [reading,meridionalRead,← e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have i := (flow_slice r he pl ht).1
  refine (plane_restricted i 0 w).trans (integral_mono i.norm.restrict
    (densitySI_integrable r he t).norm.restrict ?_)
  intro z
  change ‖flow r t z‖ ≤ ‖densitySI r t z‖
  unfold flow
  split
  · exact PiLp.norm_apply_le _ _
  simp

/-- Sufficient field strength at a preassigned physical resolution.
It depends on the corrected shapes only through uniform bounds. -/
def meridianThreshold (κ : ℝ≥0) (ρ ε η w : ℝ) :=
  (carrierSI * (8 * twoRing κ ρ) * magneticUnit ε / (η*w)) /
    (2*π*ρ*ρ / pulsePermeability)

variable {η u : ℝ}

theorem meridian_strength (sh : PolarShape κ ρ d.v d.H) (pr : 0 < ρ)
    (he : 0 < ε) (pl : 0 < Λ) (pη : 0 < η) (pw : 0 < w)
    (large : meridianThreshold κ ρ ε η w < d.l) :
    carrierSI * (8 * twoRing κ ρ) / w * (SI.light*Λ) < η * |linkedSI d ε Λ| := by
  have pk : 0 < 2*π*ρ*ρ / pulsePermeability := by have := pulsePermeability_pos; positivity
  have nn := twoRing_nonneg κ ρ
  have p₀ := carrierSI_pos
  have p₁ := magnetic_positive he
  unfold meridianThreshold at large
  have a := ((div_lt_iff₀ pk).mp large).trans_le
    ((mul_comm d.l _).le.trans (linked_amplitude d pr sh.1))
  have nz := abs_pos.mp (lt_of_le_of_lt (by positivity) a)
  have g : ratio ε (8 * twoRing κ ρ) w (linked d.v d.H pulsePermeability) < η := by
    rw [ratio,div_lt_iff₀ (mul_pos pw (abs_pos.mpr nz))]
    exact ((div_lt_iff₀ (mul_pos pη pw)).mp a).trans_eq (by ring)
  have h := mul_lt_mul_of_pos_right g (abs_linkedSI_pos d he pl nz)
  rw [linkedSI,ratio_identity he pw (mul_pos light_pos pl) nz] at h
  exact h

theorem meridional_small (sh : PolarShape κ ρ d.v d.H) (pr : 0 < ρ)
    (he : 0 < ε) (sg : Singular L rate) (pl : 0 < Λ) (sz : 1 ≤ SI.light*Λ)
    (pη : 0 < η) (p : φ ∈ Icc 0 π) (pw : 0 < w) (hu : u ∈ Icc w (40*SI.light))
    (large : meridianThreshold κ ρ ε η w < d.l) (ht : t ∈ Icc 0 10) :
    meridionalRead r φ u t < η * |linkedSI d ε Λ| := by
  have nn := twoRing_nonneg κ ρ
  have p₀ := carrierSI_pos
  have pu := pw.trans_le hu.1
  apply lt_of_le_of_lt _ (meridian_strength sh pr he pl pη pw large)
  rw [meridionalRead]
  have pp := light_pos
  refine (div_le_div_of_nonneg_right (meridional_density r sh pr he sg pl sz p hu.2 ht)
    (by positivity : 0 ≤ 2*u)).trans ?_
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < 2*w)
    (mul_le_mul_of_nonneg_left hu.1 (by norm_num))).trans_eq (by ring)

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
