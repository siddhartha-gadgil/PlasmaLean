/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityVariationBoth

/-! # Local SI bounds with explicit exterior and surface terms -/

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


variable {C ρ : ℝ} {Z : Set Space}

theorem Varies.across (k : Varies v x y u C Λ δ M)
    (p : 0 < SI.light*Λ) (pd : 0 ≤ δ)
    (mz : MeasurableSet Z) (fz : volume Z ≠ ⊤)
    (tr : Tube (pulled (SI.light*Λ) Z ∩ core v.S v.w) C)
    (ht : t ∈ Retain.I) (i : IntegrableOn (gap v Λ x y u t) Z)
    (outer : volume.real (Z \ scaledOuter v (SI.light*Λ)) ≤ ρ * volume.real Z) :
    (∫ z in Z, gap v Λ x y u t z) ≤ (δ+ρ)*volume.real Z + M*(SI.light*Λ)^2 := by
  let O := scaledOuter v (SI.light*Λ)
  have m : MeasurableSet O := v.dom.oo.measurableSet.preimage (by unfold Dilation.back; fun_prop)
  have md : MeasurableSet (pulled (SI.light*Λ) Z) := mz.preimage (by fun_prop)
  have h := k (md.inter v.dom.oo.measurableSet) inter_subset_right tr _ ht
  rw [preimage_inter,back_pulled p] at h
  have e := h (i.mono_set inter_subset_left)
  have j := MeasureTheory.integral_add_compl (μ:=volume.restrict Z) m i
  rw [Measure.restrict_restrict m,Measure.restrict_restrict m.compl,
    inter_comm O,inter_comm Oᶜ,← Set.sdiff_eq] at j
  have a : Set.EqOn (gap v Λ x y u t) (fun _ => 1) (Z \ O) := fun z hz => (gap_values z).2.2 hz.2
  rw [setIntegral_congr_fun (mz.diff m) a,setIntegral_const,smul_eq_mul,mul_one] at j
  have g := mul_le_mul_of_nonneg_left (measureReal_mono (inter_subset_left (t:=O)) fz) pd
  change (∫ z in Z ∩ O, gap v Λ x y u t z) ≤ δ*volume.real (Z ∩ O) + _ at e
  change volume.real (Z \ O) ≤ _ at outer
  linarith only [e,j,outer,g]

theorem Varies.region (k : Varies v x y u C Λ δ M)
    (p : 0 < SI.light*Λ) (pd : 0 < δ)
    (mz : MeasurableSet Z) (fz : volume Z ≠ ⊤)
    (tr : Tube (pulled (SI.light*Λ) Z ∩ core v.S v.w) C)
    (ht : t ∈ Retain.I) (i : IntegrableOn (gap v Λ x y u t) Z)
    (outer : volume.real (Z \ scaledOuter v (SI.light*Λ)) ≤ δ * volume.real Z)
    (large : M*(SI.light*Λ)^2 ≤ δ * volume.real Z) :
    (∫ z in Z, gap v Λ x y u t z) ≤ 3*δ*volume.real Z := by
  linarith only [k.across p pd.le mz fz tr ht i outer,large]

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
