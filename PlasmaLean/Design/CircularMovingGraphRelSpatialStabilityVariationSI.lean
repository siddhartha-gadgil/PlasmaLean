/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityVariation

/-! # Transfer of the local variation estimate to physical measurements -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

open Cuts PhaseData Contract Rel.Transfer
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}
    {t δ : ℝ}


theorem vary_si {S : Set Space} {M₀ : ℝ} (m : MeasurableSet S)
    (h : (∫ z in Dilation.back Λ ⁻¹' S, ‖u t z - V' t‖) ≤
      δ*volume.real (Dilation.back Λ ⁻¹' S) + M₀*Λ^2)
    (e : ∀ z ∈ Dilation.back (SI.light*Λ) ⁻¹' S,
      gap v Λ x y u t z = ‖Operation.restore u t z - V' t‖) :
    (∫ z in Dilation.back (SI.light*Λ) ⁻¹' S, gap v Λ x y u t z) ≤
      δ*volume.real (Dilation.back (SI.light*Λ) ⁻¹' S) + (SI.light*M₀)*(SI.light*Λ)^2 := by
  have d : MeasurableSet (Dilation.back Λ ⁻¹' S) := m.preimage (by unfold Dilation.back; fun_prop)
  have j : MeasurableSet (Dilation.back (SI.light*Λ) ⁻¹' S) :=
    m.preimage (by unfold Dilation.back; fun_prop)
  have h' : Dilation.back (SI.light*Λ) ⁻¹' S =
      Dilation.back SI.light ⁻¹' (Dilation.back Λ ⁻¹' S) :=
    (CompleteRun.scale_preimage _ _).symm
  rw [setIntegral_congr_fun j e,h']
  change (∫ z in Dilation.back SI.light ⁻¹' (Dilation.back Λ ⁻¹' S), ‖u t (SI.light⁻¹ • z) - V' t‖) ≤ _
  rw [physical_integral d
    (fun z => ‖u t z - V' t‖),Dilation.volume_scale Spatial.light_pos d]
  refine (mul_le_mul_of_nonneg_left h (pow_pos Spatial.light_pos 3).le).trans_eq ?_
  ring

/-- The estimate cuts through both zones and allows a detector inside
the interface layer. Coefficients are common to all traces. -/
def Varies (v : TraceVacuum l j A₀ B₀ D₀ E₀) (x : Rel.Kernel.Zone a c 1)
    (y : Rel.Kernel.Zone a c 0.9) (u : ℝ → Space → Cell) (C Λ δ M : ℝ) :=
  ∀ {S : Set Space}, MeasurableSet S → S ⊆ core v.S v.w → Tube S C →
    ∀ t ∈ Retain.I, IntegrableOn (gap v Λ x y u t) (Dilation.back (SI.light*Λ) ⁻¹' S) →
      (∫ z in Dilation.back (SI.light*Λ) ⁻¹' S, gap v Λ x y u t z) ≤
        δ*volume.real (Dilation.back (SI.light*Λ) ⁻¹' S) + M*(SI.light*Λ)^2

theorem gap_union {Z : Set Space} {M N : ℝ} (h : IntegrableOn (gap v Λ x y u t) Z)
    (f : volume Z ≠ ⊤)
    (i : (∫ z in Z ∩ A, gap v Λ x y u t z) ≤ δ*volume.real (Z ∩ A) + M*L^2)
    (o : (∫ z in Z \ A, gap v Λ x y u t z) ≤ δ*volume.real (Z \ A) + N*L^2)
    (m : MeasurableSet A) :
    (∫ z in Z, gap v Λ x y u t z) ≤ δ*volume.real Z + (M+N)*L^2 := by
  have j := MeasureTheory.integral_add_compl (μ:=volume.restrict Z) m h
  rw [Measure.restrict_restrict m,Measure.restrict_restrict m.compl,
    inter_comm A,inter_comm Aᶜ,← Set.sdiff_eq] at j
  have k := measureReal_inter_add_sdiff m f
  rw [← j,← k]
  linarith only [i,o]

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
