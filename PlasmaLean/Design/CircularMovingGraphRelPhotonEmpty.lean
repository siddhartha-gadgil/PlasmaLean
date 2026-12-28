/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPhotonStartup

/-! # A spatial startup condition allowing time-dependent radiative transfer -/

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


variable {D X H : ℝ → Space → ℝ}

/-- The required replenishment has a positive lower bound in spatial
mean. An exceptional set of times, of measure zero, is permitted. -/
theorem Record.return_bound (rec : d.Record p o draw E₀ B₀ Z F r)
    (tube : MagneticTube d ρ Λ) (he : 0 < ε) (target : 2 < magneticUnit ε * (d.l/2))
    (law : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10),
      IntegrableOn (fun z => D t z + H t z) (axisTube ρ Λ) ∧
        ∀ᵐ z ∂volume.restrict (axisTube ρ Λ), WithReturn r.system x D X H t z) :
    ∃ u : ℝ, u ∈ Ioc (0:ℝ) 10 ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 u),
      1.345 * volume.real (axisTube ρ Λ) ≤ ∫ z in axisTube ρ Λ, D t z + H t z := by
  obtain ⟨u,w,good⟩ := rec.startup tube he target
  refine ⟨u,w,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right w.2) law] with t h k
  have fin : volume (axisTube ρ Λ) ≠ ⊤ := (ENNReal.toReal_pos_iff.mp tube.volume_pos).2.ne
  have i : IntegrableOn (fun _ => (1.345:ℝ)) (axisTube ρ Λ) := integrableOn_const fin
  calc
    _ = ∫ _ in axisTube ρ Λ, (1.345:ℝ) := by rw [setIntegral_const,smul_eq_mul,mul_comm]
    _ ≤ _ := by
      refine integral_mono_ae i k.1 ?_
      filter_upwards [good t h,k.2] with z hz a
      exact (hz D X H a).le

/-- A return signal whose spatial integral starts continuously at zero
cannot support the same pulse, irrespective of its later values. -/
theorem Record.empty (rec : d.Record p o draw E₀ B₀ Z F r)
    (tube : MagneticTube d ρ Λ) (he : 0 < ε) (target : 2 < magneticUnit ε * (d.l/2))
    (cold : Tendsto (fun t => ∫ z in axisTube ρ Λ, D t z + H t z) (𝓝[>] 0) (𝓝 0)) :
    ¬ ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10),
      IntegrableOn (fun z => D t z + H t z) (axisTube ρ Λ) ∧
        ∀ᵐ z ∂volume.restrict (axisTube ρ Λ), WithReturn r.system x D X H t z := by
  intro law
  obtain ⟨u,w,b⟩ := rec.return_bound tube he target law
  have pos := mul_pos (by norm_num : (0:ℝ) < 1.345) tube.volume_pos
  obtain ⟨v,p,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (cold.eventually (gt_mem_nhds pos))
  have y : volume (Ioo 0 (min u v)) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (lt_min w.1 p))).ne'
  obtain ⟨t,ht,r⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae y
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right (min_le_left u v)) b)
  exact r.not_gt (h ⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩)

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
