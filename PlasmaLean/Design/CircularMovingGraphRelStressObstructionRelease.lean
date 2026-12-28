/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionSustained

/-! # Pressure must depart from launch on every positive interval -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

open MaxwellGroup Column MeteredRun

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

open Axis Forms CoilControl.SmoothBoundary CurvedFace Frequency Stress Vacuum
variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V G : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} (wall : WallData v H μ p₁ p₂ β i o U V G W Ψ C₁)

variable {t₀ t₁ : ℝ}
    (ht₀ : t₀ ∈ Icc (0:ℝ) 10) (ht₁ : t₁ ∈ Icc (0:ℝ) 10) (lt : t₀ < t₁)
    (mh : Measurable H) (he : 0 < ε) (pl : 0 < Λ) (sg : ∀ D, Sample.Singular D rate)

include wall ht₀ ht₁ lt mh he pl sg

/-- The charged scalar at an interior time differs on a positive-volume
part of the vessel. -/
theorem distinct :
    ∃ t ∈ Ioo t₀ t₁,
      ¬ (scalarSI r t =ᵐ[volume.restrict (Dilation.back (SI.light*Λ) ⁻¹' W)] scalarSI r 0) := by
  by_contra! h
  apply no_stepped_scalar r wall ht₀ ht₁ lt mh he pl sg
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (h t ht).trans (ae_restrict_of_ae (initial r))

/-- Every positive time interval in the pulse contains an open set of
times with uniform positive scalar error on a uniform positive volume
inside the pressure collars. The thresholds may depend on both the run
and the interval. They need not have engineering significance. -/
theorem scalar_change :
    ∃ I : Set ℝ, IsOpen I ∧ I.Nonempty ∧ I ⊆ Ioo t₀ t₁ ∧
      ∃ η V : ℝ, 0 < η ∧ 0 < V ∧ ∀ t ∈ I,
        ENNReal.ofReal V ≤ volume {z | Dilation.back (SI.light*Λ) z ∈ W ∧
          z ∈ collar v (SI.light*Λ) (SI.light*13) ∧
          η < |scalarSI r t z - scalarSI r 0 z|} := by
  obtain ⟨t,ht,n⟩ := distinct r wall ht₀ ht₁ lt mh he pl sg
  have o := wall.wall.op.preimage
    (show Continuous (Dilation.back (SI.light*Λ)) by unfold Dilation.back; fun_prop)
  obtain ⟨M,ρ,S,J,κ,b,p,e⟩ := scalar_balance r wall.wall.op mh he sg
  have f : ¬ (ρ t =ᵐ[volume.restrict (Dilation.back (SI.light*Λ) ⁻¹' W)] ρ 0) := by
    intro h
    apply n
    filter_upwards [h] with x q
    rw [e,e] at q
    exact mul_left_cancel₀ p.ne' q
  obtain ⟨I,a,d,s,η,V',i,j,h⟩ := sustained o b ht₀.1 ht₁.2 ht f
  refine ⟨I,a,d,s,η/κ,V',div_pos i p,j,?_⟩
  intro w hw
  have q := s hw
  have g := off_collar r (t:=w) ⟨ht₀.1.trans q.1.le,q.2.le.trans ht₁.2⟩
  apply (h w hw).trans
  apply measure_mono_ae
  filter_upwards [g] with z hz u
  obtain ⟨y,x⟩ := u
  rw [e,e,← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos p] at x
  refine ⟨y,?_,(div_lt_iff₀' p).mpr x⟩
  by_contra m
  rw [hz m,sub_self,abs_zero,mul_zero] at x
  exact (not_lt_of_ge i.le) x

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
