/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPhotonStartup

/-! # A bounded source region for the canonical emitted power -/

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


namespace Device


variable {tol : ℝ}

variable {τ b c ε : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

open Conduction

variable {ρ A t f₀ : ℝ}


/-- Continuous spatial representative on the undisturbed core. -/
def emitted {a : Preparation} {W : Set Space} (s : SI.System W) (x : Zone a c 1)
    (t : ℝ) (z : Space) := Gyro.gross x.control t * ‖s.B 0 z‖^2

theorem Record.emitted_eq (rec : d.Record p o draw E₀ B₀ Z F r)
    (h : t ∈ Icc (0:ℝ) 10) :
    ∀ᵐ z ∂volume.restrict (quietCore d.v (SI.light*Λ)),
      gyroReading r.system t z = emitted r.system x t z := by
  filter_upwards [rec.gyro_read h,ae_restrict_mem
    (quiet_open d.v (mul_pos light_pos rec.protected_core.positive)).measurableSet] with z eq hz
  have u := rec.protected_core.undisturbed
  rw [eq,emitted,(u.2 t h z hz.2).2,(u.2 0 (by norm_num) z hz.2).2]

theorem Record.emission_region (rec : d.Record p o draw E₀ B₀ Z F r)
    (tube : MagneticTube d ρ Λ) :
    ∃ (y : Space) (a J : ℝ), 0 < a ∧ 0 < J ∧ ball y (2*a) ⊆ axisTube ρ Λ ∧
      ∀ t ∈ Icc (0:ℝ) 10, ∀ z ∈ ball y (2*a), |emitted r.system x t z| ≤ J := by
  obtain ⟨y,hy⟩ := nonempty_of_measure_ne_zero tube.positive.ne'
  have U := (rec.protected_core.balanced 0 (by norm_num)).2.1
  have cy := (U.contDiffOn.continuousOn.continuousAt
    (U.isOpen.mem_nhds (tube.quiet hy))).norm
  let M := ‖r.system.B 0 y‖+1
  have lt : ‖r.system.B 0 y‖ < M := by unfold M; linarith
  obtain ⟨a,p,j⟩ := Metric.mem_nhds_iff.mp (inter_mem (tube.op.mem_nhds hy)
    (cy.eventually (gt_mem_nhds lt)))
  refine ⟨y,a/2,8.65*M^2,half_pos p,by unfold M; positivity,?_,?_⟩
  · rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact j.trans inter_subset_left
  intro t h z hz
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hz
  have bound : ‖r.system.B 0 z‖ < M := (j hz).2
  have m := Gyro.gross_bounds x.control h
  have l : 0 ≤ Gyro.gross x.control t := by linarith only [m.1]
  rw [emitted,abs_of_nonneg (by positivity)]
  exact mul_le_mul m.2 (by gcongr) (sq_nonneg _) (by norm_num)

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
