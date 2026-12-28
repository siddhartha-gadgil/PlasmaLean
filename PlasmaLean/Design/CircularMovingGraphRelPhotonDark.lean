/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPhotonEarly
public import PlasmaLean.Design.CircularMovingGraphRelPhotonSource

/-! # The startup obstruction for causal transport from a dark initial state -/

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


open Radiation

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}

/-- There is no solution of the stated energy balance on the same
record with this initially empty radiation field. The ray ensemble
may have arbitrary angular and frequency resolution. -/
theorem Record.dark (rec : d.Record p o draw E₀ B₀ Z F r)
    (tube : MagneticTube d ρ Λ) (he : 0 < ε) (target : 2 < magneticUnit ε * (d.l/2))
    (q : Radiation.Rays Ω ν) (X H : ℝ → Space → ℝ) :
    ¬ ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), ∀ᵐ z ∂volume.restrict (axisTube ρ Λ),
      H t z ≤ 1 ∧ WithReturn r.system x (absorbed q (emitted r.system x)) X H t z := by
  intro law
  obtain ⟨y,a,J,pa,_,sub,m⟩ := rec.emission_region tube
  have incl : ball y a ⊆ axisTube ρ Λ := (ball_subset_ball (by linarith only [pa])).trans sub
  obtain ⟨u,pu,w⟩ := early q pa m
  obtain ⟨v,pv,g⟩ := rec.startup tube he target
  have pos : volume (Ioo 0 (min u v)) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (lt_min pu.1 pv.1))).ne'
  have sm : min u v ≤ 10 := (min_le_left _ _).trans pu.2
  obtain ⟨t,h,e⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right sm) law)
  have py : 0 < volume (ball y a) := isOpen_ball.measure_pos volume (nonempty_ball.mpr pa)
  obtain ⟨l,j⟩ := lt_min_iff.mp h.2
  obtain ⟨z,hz,⟨cost,b⟩,k⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae py.ne'
    (ae_restrict_of_ae_restrict_of_subset incl (e.and (g t ⟨h.1,j⟩)))
  linarith only [cost,k _ _ _ b,(le_abs_self _).trans_lt (w t ⟨h.1,l⟩ z hz)]

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
