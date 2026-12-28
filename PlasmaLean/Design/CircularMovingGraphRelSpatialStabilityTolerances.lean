/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityGuarded

/-! # Perturbation tolerances fixed for the measured transport thresholds -/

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

open Burn.Operating

variable {η z : ℝ}

/-- The rates use the occupied reference volume, whereas heat and
particle floors use the smallest unprotected volume fraction. -/
structure Budget (v : TraceVacuum l j A₀ B₀ D₀ E₀) (s : Sensors)
    (a : Rel.Kernel.Preparation) (P : Parameters) (η δ : ℝ) : Prop where
  rate : powerCost s a.p P*δ ≤ 0.0003*Fusion.keV*lowerCount v
  heat : heatCost*δ ≤ 0.9*Fusion.keV*(η*lowerCount v)
  number : 10^20*δ ≤ 0.002*(η*lowerCount v)

theorem budget (inner : (core v.R v.z).Nonempty) (s : Sensors)
    (a : Rel.Kernel.Preparation) (P : Parameters) (p : 0 < η) :
    ∃ δ, 0 < δ ∧ Budget v s a P η δ := by
  have k := lowerCount_pos inner
  have j := joule
  have e (x y : ℝ) (py : 0 < y) : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), x*δ ≤ y :=
    ((continuous_const.mul continuous_id).continuousWithinAt.eventually
      (gt_mem_nhds (show x*(0:ℝ) < y by simpa))).mono fun _ h => h.le
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,d,i,h,n⟩ := (pos.and
    ((e (powerCost s a.p P) (0.0003*Fusion.keV*lowerCount v) (by positivity)).and
    ((e heatCost (0.9*Fusion.keV*(η*lowerCount v)) (by positivity)).and
      (e (10^20) (0.002*(η*lowerCount v)) (by positivity))))).exists
  exact ⟨δ,d,i,h,n⟩

def Adequate (q : Survey v W B d D Λ) (x : Rel.Kernel.Zone a c 1)
    (y : Rel.Kernel.Zone a c 0.9) (u : ℝ → Space → Cell) (z : ℝ) : Prop :=
  ∀ t ∈ Retain.I,
    heatCost*(∫ w in q.Z z, gap v Λ x y u t w) ≤ 0.9*Fusion.keV*q.tested.cuts.geometry.count z ∧
    10^20*(∫ w in q.Z z, gap v Λ x y u t w) ≤ 0.002*q.tested.cuts.geometry.count z

theorem Small.large (k : Small q x y u δ) (pl : 0 < Λ) (b : Budget v s a P η δ)
    (hz : z ∈ Ioc (0:ℝ) 1) (h : η ≤ z) : Adequate q x y u z := by
  intro t ht
  have j := q.threshold pl (Ioc_subset_Icc_self hz) h
  have e := (k.restrict ht (q.tested.cuts.sub_E (Ioc_subset_Icc_self hz))).2
  have p := (pow_pos (mul_pos Spatial.light_pos pl) 3).le
  constructor
  · linarith only [mul_le_mul_of_nonneg_left j (mul_nonneg
      (by norm_num : (0:ℝ) ≤ 0.9) joule.le),mul_le_mul_of_nonneg_left e heatCost_pos.le,
      mul_le_mul_of_nonneg_left b.heat p]
  linarith only [j,e,mul_le_mul_of_nonneg_left b.number p]

theorem small_cut (hz : z ∈ Ioc (0:ℝ) 1) (h : z ≤ η) (m : η ∈ Ioc (0:ℝ) 1)
    (e : ∀ t ∈ Retain.I, ∀ᵐ w ∂volume.restrict (q.Z η), gap v Λ x y u t w = 0) :
    Adequate q x y u z := by
  intro t ht
  have a := q.tested.cuts.mono (Ioc_subset_Icc_self hz) (Ioc_subset_Icc_self m) h
  have p := Retain.design_count_pos q.tested.cuts.geometry hz
  have j := joule
  rw [integral_eq_zero_of_ae ((e t ht).filter_mono (ae_mono (Measure.restrict_mono a le_rfl))),
    mul_zero,mul_zero]
  constructor <;> positivity

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
