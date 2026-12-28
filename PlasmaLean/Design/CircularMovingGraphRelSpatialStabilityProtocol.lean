/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityResolvable

/-! # A common budget for temperature, density and inventory readings -/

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


/-- A tolerance in the mean gap controls the three measurements
using only a count ceiling fixed before dilation. -/
structure Allowance (F δ : ℝ) : Prop where
  pos : 0 < δ
  profile : bandCost F * (3*δ) ≤ 0.001
  heat : heatCost * (3*δ) ≤ 0.9*Fusion.keV * (9*10^19)
  count : 10^20 * (3*δ) ≤ 0.002 * (9*10^19)

theorem allowance (F : ℝ) : ∃ δ, Allowance F δ := by
  have j := Burn.Operating.joule
  have e (x y : ℝ) (py : 0 < y) : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), x*(3*δ) ≤ y :=
    (show Continuous (fun δ : ℝ => x*(3*δ)) by fun_prop).continuousWithinAt.eventually
      (ge_mem_nhds (by simpa))
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,d,i,h,n⟩ := (pos.and
    ((e (bandCost F) 0.001 (by norm_num)).and
    ((e heatCost (0.9*Fusion.keV*(9*10^19)) (by positivity)).and
      (e (10^20) (0.002*(9*10^19)) (by norm_num))))).exists
  exact ⟨δ,d,i,h,n⟩

theorem Allowance.approved (a : Allowance F δ) {z : ℝ} (hz : z ∈ Ioc (0:ℝ) 1)
    (h : ∀ t ∈ Retain.I, (∫ w in q.Z z, gap v Λ x y u t w) ≤ 3*δ*volume.real (q.Z z)) :
    Adequate q x y u z := by
  intro t ht
  have j := q.volume_floor (Ioc_subset_Icc_self hz)
  have pp : 0 ≤ volume.real (q.Z z) := measureReal_nonneg
  constructor
  · linarith only [mul_le_mul_of_nonneg_left j
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.9) Burn.Operating.joule.le),
      mul_le_mul_of_nonneg_left (h t ht) heatCost_pos.le,mul_le_mul_of_nonneg_right a.heat pp]
  linarith only [j,h t ht,mul_le_mul_of_nonneg_right a.count pp]

def Verified (q : Survey v W B d D Λ) (x : Rel.Kernel.Zone a c 1)
    (y : Rel.Kernel.Zone a c 0.9) (u : ℝ → Space → Cell) (F : ℝ) :=
  Bands q x y u F ∧ ∀ z ∈ Ioc (0:ℝ) 1, resolution (SI.light*Λ) ≤ z → Adequate q x y u z

theorem Varies.verified {C : ℝ} (k : Varies v x y u C Λ δ M)
    (a : Allowance F δ) (pl : 1 ≤ SI.light*Λ)
    (core : ∀ z ∈ Icc (0:ℝ) (q.tested.cuts.geometry.θ/2), q.band z ⊆ scaledInner v (SI.light*Λ))
    (edge : q.band 1 ⊆ q.E \ scaledInner v (SI.light*Λ))
    (shape : ∀ z ∈ Icc (0:ℝ) 1,
      Tube (pulled (SI.light*Λ) (q.Z z) ∩ PhaseData.core v.S v.w) C ∧
      Tube (pulled (SI.light*Λ) (q.band z) ∩ PhaseData.core v.S v.w) C)
    (e : ∀ {Z : Set Space}, Z ⊆ q.E →
      resolution (SI.light*Λ)*volume.real q.E ≤ volume.real Z →
      M*(SI.light*Λ)^2 ≤ δ*volume.real Z ∧
      volume.real (Z \ scaledOuter v (SI.light*Λ)) ≤ δ*volume.real Z)
    (i : ∀ t ∈ Retain.I, IntegrableOn (gap v Λ x y u t) q.E) :
    Verified q x y u F := by
  have p := zero_lt_one.trans_le pl
  refine ⟨⟨pl,core,edge,?_⟩,?_⟩
  · intro z hz t ht
    obtain ⟨mz,sub,fz,pz⟩ := q.band_data pl hz
    have j := (i t ht).mono_set sub
    obtain ⟨g,w⟩ := e sub (annulus_volume q.tested.cuts pl hz)
    have b := k.region p a.pos mz fz (shape _ hz).2 ht j w g
    refine ⟨fz,pz,j,?_⟩
    linarith only [mul_le_mul_of_nonneg_left b (bandCost_pos F).le,
      mul_le_mul_of_nonneg_right a.profile pz.le]
  intro z hz l
  have h := Ioc_subset_Icc_self hz
  have v := q.tested.cuts.reg _ h
  have s := q.tested.cuts.sub_E h
  have y := mul_le_mul_of_nonneg_right l (show 0 ≤ volume.real q.E from measureReal_nonneg)
  rw [← q.tested.cuts.size z h] at y
  obtain ⟨g,w⟩ := e s y
  exact a.approved hz (fun t ht => k.region p a.pos v.op.measurableSet v.bd.measure_lt_top.ne
    (shape _ h).1 ht ((i t ht).mono_set s) w g)

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
