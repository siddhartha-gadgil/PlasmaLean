/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteReading

/-! # Characteristic transport and local physical readings after dilation -/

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

variable {τ b c a : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 (Gyro.epsVac/a^2)
      (MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

open Conduction

open Bath
variable {ρ M t χ : ℝ} {G : Space → ℝ}
open Brightness

/-- Original-time characteristic formula in terms of the physical
field only. Here n is the load factor of the unscaled optical band. -/
def diluteRay {W : Set Space} {j : Preparation} {u : ℝ}
    (a : ℝ) (s : SI.System W) (x : Zone j u 1) (n t : ℝ) (z v : Space) :=
  let b := fun y => ‖(a^2)⁻¹ • s.B 0 y‖
  let f := fun r => a^2 * (Gyro.gross x.control r * b (z-(t-r) • v)^2)
  let g := fun r => a^2 * (Hue.rate x.control r * b (z-(t-r) • v) / n)
  let q := n * b (z - t • v) * Hue.localTemp x.control 0
  along g f q t

theorem Record.dilute_launch (rec : d.Record p o draw E₀ B₀ Z F r)
    (ha : 0 < a) (env : MagneticEnvelope d Gyro.epsVac ρ Λ M G)
    (n : ℝ) {z : Space} (hz : z ∈ axisTube ρ Λ) :
    Tint.seed x.control (n/a) (fun y => Real.sqrt (G y)) z =
      n * ‖(a^2)⁻¹ • r.system.B 0 z‖ * Hue.localTemp x.control 0 := by
  rw [Tint.seed,Tint.source,dilute_root (t := 0) ha env rec.protected_core.undisturbed (by norm_num) hz,
    physical_norm ha]
  ring

theorem Record.dilute_local (rec : d.Record p o draw E₀ B₀ Z F r)
    (ha : 0 < a) (env : MagneticEnvelope d Gyro.epsVac ρ Λ M G) (n : ℝ)
    (ht : t ∈ Icc (0:ℝ) 10) {z : Space} (hz : z ∈ axisTube (ρ/2) Λ)
    {v : Space} (hv : ‖v‖ ≤ SI.light) :
    Tint.ray (Tint.transfer x.control (n/a) env.continuous.sqrt)
      (Tint.seed x.control (n/a) (fun y => Real.sqrt (G y))) t z v =
      diluteRay a r.system x n t z v := by
  have launch := env.cone.ray t ht 0 ⟨le_rfl,ht.1⟩ z hz v hv
  rw [sub_zero] at launch
  rw [Tint.ray,rec.dilute_launch ha env n launch]
  unfold Medium.intensity Medium.beam diluteRay
  apply along_congr ht.1
  · intro u hu
    dsimp only
    rw [Tint.rate x.control _ _ ⟨hu.1,hu.2.trans ht.2⟩,ray_point,
      dilute_root (t := 0) ha env rec.protected_core.undisturbed (by norm_num)
        (env.cone.ray t ht u hu z hz v hv),physical_norm ha,div_div_eq_mul_div]
    field_simp
  intro u hu
  dsimp only
  rw [Tint.emitted x.control _ _ ⟨hu.1,hu.2.trans ht.2⟩,ray_point,
    dilute_root (t := 0) ha env rec.protected_core.undisturbed (by norm_num)
      (env.cone.ray t ht u hu z hz v hv),physical_norm ha]
  field_simp

/-- Photon energy per initial electron in physical coordinates. -/
def physicalRay (a : ℝ) (m : Medium) (q : Space → ℝ) (t : ℝ) (z v : Space) :=
  Tint.ray m q (t/a^2) (Dilation.back (a^2) z) v

theorem physical_value (ha : 0 < a) (m : Medium) (q : Space → ℝ) (t : ℝ) (z v : Space) :
    physicalRay a m q (a^2*t) (a^2 • z) v = Tint.ray m q t z v := by
  rw [physicalRay,Dilation.back,mul_div_cancel_left₀ _ (by positivity),inv_smul_smul₀ (by positivity)]

theorem physical_equation (ha : 0 < a) (m : Medium) (q : Space → ℝ) (t : ℝ) (z v : Space) :
    HasDerivAt (fun u => physicalRay a m q u (a^2 • z - (a^2*t) • v + u • v) v)
      (m.emission t z/a^2 - m.rate t z/a^2 * Tint.ray m q t z v) (a^2*t) := by
  have e := Tint.equation m q t (z - t • v) v
  rw [sub_add_cancel] at e
  have h : HasDerivAt (fun u : ℝ => u/a^2) (1/a^2) (a^2*t) :=
    (hasDerivAt_id' (a^2*t)).div_const _
  have w : a^2 ≠ 0 := by positivity
  have j := (show HasDerivAt (fun s => Tint.ray m q s (z - t • v + s • v) v)
    (m.emission t z - m.rate t z * Tint.ray m q t z v) (a^2*t/a^2) by
      rw [mul_div_cancel_left₀ _ w]; exact e).comp (a^2*t) h
  rw [show m.emission t z/a^2 - m.rate t z/a^2 * Tint.ray m q t z v =
    (m.emission t z - m.rate t z * Tint.ray m q t z v) * (1/a^2) by ring]
  convert j using 1
  funext u
  simp only [Function.comp_def,physicalRay,Dilation.back,smul_add,smul_sub,
    ← smul_smul,inv_smul_smul₀ w]
  rw [smul_smul,mul_comm,← div_eq_mul_inv]

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
