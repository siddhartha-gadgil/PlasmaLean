/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorReference

/-! # Localization preserves the integrated signed opening coefficient -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial

open Forms Vacuum Design.RationalStellarator Rotation
open scoped NNReal

variable {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}

open PhaseData Fields.QSRank CurvedFace CoilControl.SmoothBoundary

variable {τ b ρ θ : ℝ} {w : Device τ b}

variable {c : ℝ} (d : Device τ b) (x : Zone d.a c 1) (y : Zone d.a c 0.9)
    (p : SectorProfile ρ) (u v : ℝ)

/-- The two angular labels can have different conventions for the
sign of cylindrical radius. Account for each separately. -/
def sectorCoefficient (e : ℝ) (q : Plane) :=
  let X := components d.Ψ d.i d.v.F q
  let Y := components d.Ψ d.i d.v.G q
  let W := components d.Ψ d.o d.v.G q
  let V := components d.Ψ d.o (d.H+d.v.correction.Y) q
  p.angular u q.2 * ‖poloidal d.Ψ d.i q‖ * (impulse x e true X Y 1 + impulse y e false X Y 1) +
    p.angular v q.2 * ‖poloidal d.Ψ d.o q‖ * impulse y e true W V 1

private theorem read_scaled {X : ℝ → Space} (a : Readable X) (u : ℝ) :
    Readable (fun s => u • X s) := a.const_mul u

private theorem circulation_scaled (X : ℝ → Space) (u : ℝ) :
    circulation (fun s => u • X s) = u * circulation X := by
  simp only [circulation,PiLp.smul_apply,smul_eq_mul,intervalIntegral.integral_const_mul]

private theorem sector_sum (e φ : ℝ) :
    (∫ s, sectorCoefficient d x y p u v e (s,φ) ∂angles) =
      sumImpulse x y e 1
        (fun s => p.angular u φ • column d.Ψ d.i d.v.F φ s)
        (fun s => p.angular u φ • column d.Ψ d.i d.v.G φ s)
        (fun s => p.angular v φ • column d.Ψ d.o d.v.G φ s)
        (fun s => p.angular v φ • column d.Ψ d.o (d.H+d.v.correction.Y) φ s) := by
  rw [angles,← intervalIntegral.integral_of_le two_pi_pos.le]
  simp only [sectorCoefficient,sumImpulse,column,impulse_smul x e zero_le_one,
    impulse_smul y e zero_le_one,mul_add,mul_assoc]

private theorem labels (d : Device τ b) {σ : ℝ}
    (o : Oriented d.Ψ d.i (torusMap d.v.R d.v.z) σ) (φ : ℝ) :
    (Readable (column d.Ψ d.i d.v.F φ) ∧ circulation (column d.Ψ d.i d.v.F φ) = 0) ∧
    (Readable (column d.Ψ d.i d.v.G φ) ∧ circulation (column d.Ψ d.i d.v.G φ) =
      -σ * Stress.meridional (torusMap d.v.R d.v.z) d.v.G 0) ∧
    (Readable (column d.Ψ d.o d.v.G φ) ∧ circulation (column d.Ψ d.o d.v.G φ) =
      -σ * Stress.meridional (torusMap d.v.R d.v.z) d.v.G 0) ∧
    (Readable (column d.Ψ d.o (d.H+d.v.correction.Y) φ) ∧
      circulation (column d.Ψ d.o (d.H+d.v.correction.Y) φ) = 0) := by
  obtain ⟨ρ,u⟩ := oriented d.wall.reg d.o d.wall.last
  have a := d.v.dom.inner
  have b := d.v.dom.outer
  have ri := read_column a d.wall.first o (B := d.v.F) φ (fun q =>
    d.v.coreVac.contDiffOn.continuousOn.continuousAt
      (d.v.coreVac.isOpen.mem_nhds (d.v.dom.inside (mem_range_self q)).1))
  have si := read_column a d.wall.first o (B := d.v.G) φ (fun q =>
    d.v.shellVac.contDiffOn.continuousOn.continuousAt
      (d.v.shellVac.isOpen.mem_nhds (d.v.dom.inside (mem_range_self q)).2))
  have so := read_column b d.wall.last u (B := d.v.G) φ (fun q =>
    d.v.shellVac.contDiffOn.continuousOn.continuousAt
      (d.v.shellVac.isOpen.mem_nhds (d.v.dom.outside (mem_range_self q)).1))
  have ro := read_column b d.wall.last u (B := d.H + d.v.correction.Y) φ
    (fun _ => (d.field_continuous.add d.v.correction.cy.continuous).continuousAt)
  refine ⟨⟨ri,?_⟩,⟨si,?_⟩,⟨so,?_⟩,⟨ro,?_⟩⟩
  · rw [column_period a d.wall.first o,core_zero d.wall,mul_zero]
  · rw [column_period a d.wall.first o,neg_mul,neg_mul,
      signed_match d.wall o u φ 0,signed_match d.wall o u 0 0]
  · rw [column_period b d.wall.last u,neg_mul,neg_mul,signed_match d.wall o u 0 φ]
  have z : Stress.meridional (torusMap d.v.S d.v.w) (d.H + d.v.correction.Y) φ = 0 := d.outer φ
  rw [column_period b d.wall.last u,z,mul_zero]

theorem sector_row (ne : e ≠ 0) :
    ∃ c : ℝ, ∀ φ, (∫ s, sectorCoefficient d x y p u v e (s,φ) ∂angles) =
      p.angular u φ * launchImpulse d x y e 1 0 + (p.angular u φ - p.angular v φ)*c := by
  obtain ⟨σ,o⟩ := oriented d.wall.reg d.i d.wall.first
  refine ⟨reduced y e / 4 * (-σ * Stress.meridional (torusMap d.v.R d.v.z) d.v.G 0),?_⟩
  intro φ
  obtain ⟨⟨a,z⟩,⟨b,f⟩,⟨c,g⟩,⟨h,l⟩⟩ := labels d o φ
  rw [sector_sum,sum_eq x y e zero_le_one (read_scaled a _) (read_scaled b _)
    (read_scaled c _) (read_scaled h _),(launch_signed d x y o ne one_pos 0).1]
  simp only [circulation_scaled,z,f,g,l]
  ring

theorem sector_period (ne : e ≠ 0) :
    (∫ φ, ∫ s, sectorCoefficient d x y p u v e (s,φ) ∂angles ∂angles) =
      launchImpulse d x y e 1 0 := by
  obtain ⟨C,k⟩ := sector_row d x y p u v ne
  have a := p.angular_integrable u
  have b := p.angular_integrable v
  simp_rw [k]
  have h : Integrable (fun φ => (p.angular u φ-p.angular v φ)*C) angles := (a.sub b).mul_const _
  rw [integral_add (a.mul_const _) h,integral_mul_const,
    integral_mul_const,integral_sub a b,p.angular_mass,p.angular_mass]
  ring

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
