/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinSectorBudget

/-! # Separating local and whole-tube photon requirements -/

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

open Bath.Burn.Rel.Einstein Grey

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

open Bath
variable {ρ M t χ : ℝ} {G : Space → ℝ}




open Axis

theorem axis_contrast
    (a : CoreStrength (core d.v.R d.v.z) (d.l⁻¹ • d.v.field d.H))
    (he : 0 < ε) (field : magneticUnit ε * d.l ∈ Icc (2100:ℝ) 3900) :
    ‖magneticUnit ε • d.v.field d.H (circle 0)‖ ≤ 4974 ∧
    5650 < ‖magneticUnit ε • d.v.field d.H (circle Real.pi)‖ := by
  have p := magnetic_positive he
  have q : 0 < magneticUnit ε * d.l := lt_of_lt_of_le (by norm_num) field.1
  have j := pos_of_mul_pos_right q p.le
  have eq (t : ℝ) :
      ‖magneticUnit ε • d.v.field d.H (circle t)‖ =
        (magneticUnit ε*d.l) * ‖(d.l⁻¹ • d.v.field d.H) (circle t)‖ := by
    rw [← Real.norm_of_nonneg q.le,← norm_smul,Pi.smul_apply,smul_smul,
      mul_assoc,mul_inv_cancel₀ j.ne',mul_one]
  rw [eq,eq]
  have m := (abs_lt.mp (a.axis 0)).2
  have n := (abs_lt.mp (a.axis Real.pi)).1
  rw [Real.cos_zero] at m
  rw [Real.cos_pi] at n
  constructor
  · linarith only [mul_lt_mul_of_pos_left m q,field.2]
  linarith only [mul_lt_mul_of_pos_left n q,field.1]

theorem Record.sector_contrast (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G)
    (slow : SlowlyVarying ρ Λ G) (large : 20/(ρ/2) ≤ Λ)
    (a : CoreStrength (core d.v.R d.v.z) (d.l⁻¹ • d.v.field d.H))
    (he : 0 < ε) (field : magneticUnit ε * d.l ∈ Icc (2100:ℝ) 3900) :
    d.SectorTest r ρ G (Brightness.transfer x.control sectorCount env.continuous)
      p (o.history r) ∧
    TooWide r.system x (axisTube (ρ/2) Λ) (firstMode d ε ρ) (lastMode d ε ρ) := by
  have k := axis_contrast a he field
  refine ⟨rec.sector_budget env slow large k.1,
    rec.too_wide env he (by linarith only [field.1]) ?_⟩
  have h : (SI.light*Λ) • circle Real.pi ∈ axisTube ρ Λ := by
    change (SI.light*Λ)⁻¹ • (SI.light*Λ) • circle Real.pi ∈ thickening ρ mirrorAxis
    rw [inv_smul_smul₀ (mul_pos light_pos env.cone.outer.scale).ne']
    exact self_subset_thickening env.cone.outer.radius mirrorAxis
      ⟨Real.pi,⟨neg_le_self Real.pi_pos.le,le_rfl⟩,rfl⟩
  apply le_trans _ (env.extrema h).2
  rw [env.onTube _ h,Dilation.back,inv_smul_smul₀ (mul_pos light_pos env.cone.outer.scale).ne']
  exact pow_le_pow_left₀ (by norm_num) k.2.le 2


end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
