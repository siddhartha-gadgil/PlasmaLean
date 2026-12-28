/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGyroSingle
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagnetic
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossRecord

/-! # Gross and escaping power of the electrons on a recorded high-field tube -/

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


/-- Integrate the single-electron power against the measured local SI
phase, converting back to keV per initial electron per second. -/
def gyroReading {W : Set Space} (s : SI.System W) (t : ℝ) (z : Space) :=
  Gyro.observed (s.B t z) (SI.phase (s.u 2) t z)

theorem Record.gyro_read (rec : d.Record p o draw E₀ B₀ Z F r) (h : t ∈ Icc (0:ℝ) 10) :
    ∀ᵐ z ∂volume.restrict (quietCore d.v (SI.light*Λ)),
      gyroReading r.system t z = Gyro.gross x.control t * ‖r.system.B t z‖^2 := by
  filter_upwards [Gross.quiet x r rec.protected_core.positive h] with z hz
  rw [gyroReading,hz 2,Gyro.on_core x h]

/-- At each time the microscopic measurement gives a lower bound for
gross emitted power almost everywhere throughout the open tube. -/
theorem Record.gyro_floor (rec : d.Record p o draw E₀ B₀ Z F r)
    (tube : MagneticTube d ρ Λ) (he : 0 < ε) (pa : 0 ≤ A)
    (target : A < magneticUnit ε * (d.l/2)) (h : t ∈ Icc (0:ℝ) 10) :
    ∀ᵐ z ∂volume.restrict (axisTube ρ Λ),
      4.45 * A^2 < gyroReading r.system t z := by
  filter_upwards [ae_restrict_mem tube.op.measurableSet,
    ae_restrict_of_ae_restrict_of_subset tube.quiet (rec.gyro_read h)] with z hz read
  have b := tube.high r he target rec.protected_core.undisturbed t h z hz
  rw [read]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (by gcongr : A^2 < ‖r.system.B t z‖^2)
    (by norm_num)) (mul_le_mul_of_nonneg_right (Gyro.gross_bounds x.control h).1 (sq_nonneg _))

/-- Heat required by a particular prescribed escaping fraction. The
exceptional spatial null set may depend on the observation time. -/
theorem Record.gyro_heat (rec : d.Record p o draw E₀ B₀ Z F r)
    (tube : MagneticTube d ρ Λ) (he : 0 < ε) (pa : 0 ≤ A)
    (target : A < magneticUnit ε * (d.l/2)) (pf : 0 ≤ f₀) (high : 3.7 ≤ f₀*A^2) :
    ∃ u : ℝ, u ∈ Ioc (0:ℝ) 10 ∧ ∀ t ∈ Ioo 0 u, ∀ᵐ z ∂volume.restrict (axisTube ρ Λ),
      ∀ f X H : ℝ → ℝ, f₀ ≤ f t → 0 ≤ X t →
        Gyro.Balance x (fun s => f s * gyroReading r.system s z) X H t →
        0.01 + 4.45 * (f₀*A^2-3.7) < H t := by
  obtain ⟨u,w,good⟩ := Gyro.window x.control
  refine ⟨u,w,?_⟩
  intro t ht
  have h : t ∈ Ioo (0:ℝ) 10 := ⟨ht.1,ht.2.trans_le w.2⟩
  have j := Ioo_subset_Icc_self h
  filter_upwards [ae_restrict_mem tube.op.measurableSet,
    ae_restrict_of_ae_restrict_of_subset tube.quiet (rec.gyro_read j)] with z hz read
  intro f X H lo nn e
  have b := tube.high r he target rec.protected_core.undisturbed t j z hz
  have m : f₀*A^2 ≤ f t*‖r.system.B t z‖^2 :=
    mul_le_mul lo (by gcongr) (sq_nonneg _) (pf.trans lo)
  have a := (Gyro.gross_bounds x.control j).1
  have y := Gyro.required x h e
  rw [read] at y
  linarith only [y,nn,good _ ht,
    mul_le_mul_of_nonneg_left m (show 0 ≤ Gyro.gross x.control t by linarith only [a]),
    mul_le_mul_of_nonneg_right a (sub_nonneg.mpr high)]

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
