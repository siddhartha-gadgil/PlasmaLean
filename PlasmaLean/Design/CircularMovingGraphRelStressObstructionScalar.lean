/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionBasis
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionTensor

/-! # The scalar obstruction for anisotropic kinetic cells -/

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

open Planar.Kinetic

/-- One third of the trace, in pascals, evaluated at physical space points. -/
def scalarSI (t : ℝ) (z : Space) := scalar (r.cells t (Spatial.back z))

/-- The SI observable is a third of the represented stress trace. -/
theorem scalar_eq (t : ℝ) (z : Space) :
    scalarSI r t z = (∑ j, r.stressSI t (axes j) (axes j) z) / 3 := rfl

/-- A completely empty cell has zero pressure. -/
theorem scalar_zero : scalar 0 = 0 := by simp [scalar,charged_zero]

/-- On a reacting inventory at positive density the trace recovers
the prescribed homogeneous pressure throughout the pulse. -/
theorem scalar_inventory {n : ℝ} (w : Rel.Kernel.Zone a c n)
    {t : ℝ} (ht : t ∈ Icc 0 10) :
    scalar ((inventory w).cell t) = 512696.52288*n := by
  simp only [scalar,charged_inventory w ht,real_inner_self_eq_norm_sq,axes.norm_eq_one,
    Fin.sum_univ_three]
  ring

/-- At launch the represented scalar agrees with the stepped profile. -/
theorem initial :
    ∀ᵐ z ∂volume,
      scalarSI r 0 z = v.pressure 512696.52288 461426.870592 (Dilation.back (SI.light*Λ) z) := by
  filter_upwards [r.stress_initial] with z e
  simp only [scalar_eq,e,equilibriumStress,real_inner_self_eq_norm_sq,axes.norm_eq_one,
    Fin.sum_univ_three]
  ring

/-- Away from the two fronts the launch scalar is preserved. -/
theorem off_collar {t : ℝ} (ht : t ∈ Icc 0 10) :
    ∀ᵐ z ∂volume, z ∉ collar v (SI.light*Λ) (SI.light*13) →
      scalarSI r t z = scalarSI r 0 z := by
  filter_upwards [r.stress_off_collar ht,r.stress_initial] with z e f h
  simp only [scalar_eq,e h,f]

/-- Every represented cell has the same density bound and momentum cap. -/
theorem packed (t : ℝ) (z : Space) :
    Packed P (P.A+10*N) L (r.cells t z) := by
  have a : 0 ≤ P.A+10*N := by
    obtain ⟨p,hp⟩ := (r.traces.box 0 0).exists
    exact hp.1.trans hp.2
  exact ⟨a,r.traces.box t z,r.traces.fuel t z,r.traces.support t z⟩

include wall ht₀ ht₁ lt mh he pl sg

/-- The charged scalar cannot maintain a positive floor throughout the
plasma and vanish in the surrounding vacuum, even allowing anisotropy. -/
theorem no_scalar_floor {p : ℝ} (hp : 0 < p) :
    ¬ (∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      ∀ᵐ z ∂volume.restrict (Dilation.back (SI.light*Λ) ⁻¹' W),
      (Dilation.back (SI.light*Λ) z ∈ closure (core v.S v.w) → p ≤ scalarSI r t z) ∧
      (Dilation.back (SI.light*Λ) z ∉ closure (core v.S v.w) → scalarSI r t z = 0)) := by
  intro h
  obtain ⟨δ,pδ,d⟩ := coercive (X:=axes 0)
    (norm_ne_zero_iff.mp ((axes.norm_eq_one 0).trans_ne one_ne_zero)) (P.A+10*N) L hp
  apply no_charged_floor r wall ht₀ ht₁ lt mh he pl sg (axes 0) pδ
  filter_upwards [h] with t f
  filter_upwards [f] with z a
  exact ⟨fun i => d (packed r t (Spatial.back z)) (a.1 i),
    fun i Y => vacuum_row (packed r t (Spatial.back z)) (a.2 i) Y⟩

/-- Equality even of the scalar pressure is impossible on every positive
time interval, with no stationarity assumption on either field. -/
theorem no_stepped_scalar :
    ¬ (∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      ∀ᵐ z ∂volume.restrict (Dilation.back (SI.light*Λ) ⁻¹' W),
        scalarSI r t z = v.pressure 512696.52288 461426.870592 (Dilation.back (SI.light*Λ) z)) := by
  intro h
  apply no_scalar_floor r wall ht₀ ht₁ lt mh he pl sg
    (show (0:ℝ) < 461426.870592 by norm_num)
  filter_upwards [h] with t a
  filter_upwards [a,ae_restrict_of_ae (occupied wall (mul_pos light_pos pl)).2.2.2] with z e q
  rw [e]
  exact q

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
