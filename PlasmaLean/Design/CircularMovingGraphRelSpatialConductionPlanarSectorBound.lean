/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorFace

/-! # Dilation limit of the geometric charge bound over both interfaces -/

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
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}


variable {amp scale budget : ℕ → ℝ} {α : Fin 6 → ℝ}
    {d₀ : 0 ≤ par.A + 10*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}


open Forms Vacuum Design.RationalStellarator Rotation
open scoped NNReal
open PhaseData Fields.QSRank CurvedFace CoilControl.SmoothBoundary
variable {ρ : ℝ} {A B J : Space → Space}

open MeteredRun

theorem volumeTest_bands (w : Device τ b) (i : Integrable A) (pl : 0 < Λ)
    (m : Measurable J) (bd : ∀ z, ‖J z‖ ≤ C)
    (off : ∀ᵐ z, z ∉ collar w.v Λ 13 → J z = 0)
    (sep : Disjoint (sheetBand w.Ψ w.i Λ 13) (sheetBand w.Ψ w.o Λ 13)) :
    volumeTest Λ J A =
      bandTest w.Ψ w.i 13 Λ J A + bandTest w.Ψ w.o 13 Λ J A := by
  have a : Integrable (fun x => ⟪J x,A (Dilation.back Λ x)⟫) volume :=
    int_pairing m bd (i.comp_smul (inv_ne_zero pl.ne'))
  rw [volumeTest,bandTest,bandTest,← mul_add,← setIntegral_union sep
    ((device_outer w).compact_band Λ 13).measurableSet a.integrableOn a.integrableOn]
  congr 1
  symm
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [off] with z h b
  have k : z ∉ collar w.v Λ 13 := fun c => b (collar_in_bands w pl 13 c)
  rw [h k,inner_zero_left]

namespace BodyMask
variable (m : BodyMask w) (p : SectorProfile ρ) (θ : ℝ) (a : MeridionalForm w)

/-- A single normal-flux bound controls every fixed angular sector at
large dilations. The threshold can depend on the smooth profile. -/
theorem correction_bound {K : ℝ} (nn : 0 ≤ C)
    (i : ∀ q ∈ angularBox, |normalFlux w.Ψ w.i q| ≤ K)
    (o : ∀ q ∈ angularBox, |normalFlux w.Ψ w.o q| ≤ K)
    {δ : ℝ} (small : 0 < δ) :
    ∀ᶠ Λ : ℝ in atTop, ∀ J : Space → Space, Measurable J → (∀ z, ‖J z‖ ≤ C) →
      (∀ᵐ z, z ∉ collar w.v Λ 13 → J z = 0) →
      |volumeTest Λ J (m.correction p θ a)| < C*K * (52*(2*π)) + δ := by
  obtain ⟨β,u⟩ := m.normal_trace p θ a (device_inner w) (inner_body w) a.zero_inner a.inner
  obtain ⟨γ,v⟩ := m.normal_trace p θ a (device_outer w) (outer_body w) a.zero_outer a.outer
  have r := m.correction_reference p θ a
  have c := r.regular.continuous
  have h := (((device_inner w).error_limit c 13).const_mul C).add
    (((device_outer w).error_limit c 13).const_mul C)
  rw [mul_zero,zero_add] at h
  have pos : 0 ≤ (13:ℝ) := by norm_num
  filter_upwards [eventually_gt_atTop (0:ℝ),bands_disjoint w 13,h.eventually_lt_const small,
    (device_inner w).band_compare (C:=C) c pos,
    (device_outer w).band_compare (C:=C) c pos] with Λ pl sep b l t J f d z
  rw [volumeTest_bands w (c.integrable_of_hasCompactSupport r.compact) pl f d z sep]
  apply (abs_add_le _ _).trans_lt
  have x := (abs_sub_abs_le_abs_sub _ _).trans (l _ f d)
  have y := (abs_sub_abs_le_abs_sub _ _).trans (t _ f d)
  linarith [normal_face_bound (device_inner w) p β u nn d i Λ,
    normal_face_bound (device_outer w) p γ v nn d o Λ]

end BodyMask

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
