/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGyroRecord

/-! # Obstruction on a positive-volume region of the recorded system -/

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


/-- With the prescribed stocks and sources, even a balance law that is
required only at almost every time and almost every position in this
tube fails under the stated lower bound on the escaping fraction. -/
theorem Record.gyro_obstruction (rec : d.Record p o draw E₀ B₀ Z F r)
    (tube : MagneticTube d ρ Λ) (he : 0 < ε) (pa : 0 ≤ A)
    (target : A < magneticUnit ε * (d.l/2)) (pf : 0 ≤ f₀) (high : 3.7 ≤ f₀*A^2)
    (f X H : Space → ℝ → ℝ) :
    ¬ ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), ∀ᵐ z ∂volume.restrict (axisTube ρ Λ),
      f₀ ≤ f z t ∧ 0 ≤ X z t ∧ H z t ≤ 0.01 + 4.45*(f₀*A^2-3.7) ∧
        Gyro.Balance x (fun s => f z s * gyroReading r.system s z) (X z) (H z) t := by
  intro law
  obtain ⟨u,w,goal⟩ := rec.gyro_heat tube he pa target pf high
  have pos : volume (Ioo 0 u) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr w.1)).ne'
  obtain ⟨t,ht,e⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right w.2) law)
  obtain ⟨z,_,⟨lo,nn,hq,eq⟩,j⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae tube.positive.ne'
    (e.and (goal t ht))
  exact (j (f z) (X z) (H z) lo nn eq).not_ge hq

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
