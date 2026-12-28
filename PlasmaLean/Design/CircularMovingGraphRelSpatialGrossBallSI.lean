/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossChartPositive

/-! # Physical radii and positive volume labels -/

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


namespace Gross

theorem resize_ball (u : Space) {ρ : ℝ} (p : 0 < ρ) :
    resize u ρ '' ball (0:Space) 1 = ball u ρ := by
  ext z
  obtain ⟨v,rfl⟩ := (resizeMap u p).surjective z
  change (resizeMap u p) v ∈ (resizeMap u p) '' ball (0:Space) 1 ↔ _
  rw [(resizeMap u p).injective.mem_set_image]
  change v ∈ ball (0:Space) 1 ↔ ρ • v + u ∈ ball u ρ
  rw [mem_ball_zero_iff,mem_ball,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg p.le]
  exact ⟨fun h => (mul_lt_mul_of_pos_left h p).trans_eq (mul_one _),
    fun h => (mul_lt_mul_iff_right₀ p).mp (h.trans_eq (mul_one _).symm)⟩

theorem small_labels (u : Space) (E : Set Space) {j : ℝ} (p : 0 < j) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, volume.real (ball u ρ) / volume.real E < j := by
  have m : Continuous (fun a : ℝ => a^3 * (Real.pi*4/3) / volume.real E) := by fun_prop
  have h : (0:ℝ)^3 * (Real.pi*4/3) / volume.real E < j := by simpa
  filter_upwards [self_mem_nhdsWithin,
    (m.continuousWithinAt (x:=0) (s:=Ioi 0)).eventually (gt_mem_nhds h)] with ρ hρ v
  rwa [ball_volume u (le_of_lt hρ)]

end Gross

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

variable {frac joules : ℝ}


variable {u : Space} {w ρ : ℝ}

theorem Record.si_ball (rec : d.Record p o draw E₀ B₀ Z F r)
    (a : d.Fits u w) (m : d.RoundMarkers u w Λ p.E p.U)
    (j : ρ ∈ Ioc (0:ℝ) (SI.light*Λ*w)) :
    let D := SI.light*Λ
    let A := ball (D • u) ρ
    let q := volume.real A / volume.real p.E
    q ∈ Ioc (0:ℝ) 1 ∧ p.U q = A ∧ closure A ⊆ quietCore d.v D := by
  intro D A q
  have pd : 0 < D := mul_pos light_pos rec.protected_core.positive
  have h : ρ/D ∈ Ioc (0:ℝ) w :=
    ⟨div_pos j.1 pd,(div_le_iff₀ pd).mpr (j.2.trans_eq (mul_comm D w))⟩
  have eq : Gross.region (ball u (ρ/D)) D = A := by
    unfold A
    rw [Gross.region,Dilation.scaled_region pd,Gross.scale_ball pd,mul_div_cancel₀ _ pd.ne']
  obtain ⟨t,g,k⟩ := rec.round_cut a m h
  rw [show SI.light*Λ = D from rfl,eq] at t g
  refine ⟨t,g,?_⟩
  rw [← eq]
  exact ((Homeomorph.smulOfNeZero D pd.ne').image_closure _).symm.subset.trans k

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
