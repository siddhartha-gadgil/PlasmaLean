/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityStartup

/-! # Measured kinetic startup and absorbed event gain -/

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

open Rel.Transfer PhotonCost PhaseData

theorem initial_lower {n : ℝ} (z : Rel.Kernel.Zone a c n) : 39.23 < z.thermal 0 := by
  have t : (0:ℝ) ∈ Icc 0 10 := by norm_num
  have e : z.control.k 0 ∈ Ioo 16.74 31.65 :=
    (z.control.readout t).kinetic a.p.electrons.1 a.p.electrons.2.1
  have d := Rel.Kernel.launch_bounds a.ht a.fuel
  rw [Rel.Kernel.Zone.thermal,Rel.Kernel.thermalStock,z.s.zb,z.s.zf,z.initial_fuel]
  linarith only [e.1,d.1.1,d.2.1]

theorem reference_bounds (inner : (core v.R v.z).Nonempty)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9) :
    0 < referenceHeat v x y ∧ referenceHeat v x y ≤ 49.316*pulseVolume v := by
  have j := pulseVolume_pos inner
  have a : 0 ≤ volume.real (core v.R v.z) := ENNReal.toReal_nonneg
  have b : 0 ≤ volume.real (core v.S v.w \ core v.R v.z) := ENNReal.toReal_nonneg
  unfold pulseVolume at j
  unfold referenceHeat pulseVolume
  constructor
  · linarith only [j,mul_le_mul_of_nonneg_left (initial_lower x).le a,
      mul_le_mul_of_nonneg_left (initial_lower y).le b]
  linarith only [mul_le_mul_of_nonneg_left x.initial.le a,
    mul_le_mul_of_nonneg_left y.initial.le b]

/-- The electron count and laboratory launch heat use the actual
perturbed distributions. The first ratio charges 50 keV per measured
initial electron. The second divides by the measured kinetic stock. -/
structure Absorbed (Λ : ℝ) (u : ℝ → Space → Cell) (Y : ℝ) : Prop where
  count_int : Integrable (fun z => rawCount (u 0 z) 2)
  heat_int : Integrable (fun z => cellHeat (u 0 z))
  count_pos : 0 < electrons u Λ
  heat_pos : 0 < heat u Λ
  budget : heat u Λ < 50 * electrons u Λ
  gain : 16.398 < 17589 * Y / (50 * electrons u Λ)
  kinetic : 16.398 < 17589 * Y / heat u Λ

theorem Yield.absorbed (inner : (core v.R v.z).Nonempty)
    (cfg : Settings s P M P' L c) (h : Column.Shared x y M P')
    (pl : 0 < Λ) (tr : Traced r u) (small : tol ∈ Icc (0:ℝ) 0.001)
    (g : Yield v Λ tol a.p P u) : Absorbed Λ u (released v Λ a.p P u 10) := by
  obtain ⟨q,k⟩ := startup cfg h pl tr
  obtain ⟨b,m⟩ := reference_bounds inner x y
  have p := pulseVolume_pos inner
  have l : 0 < 1-tol := by linarith [small.2]
  have z : 0 < 1+tol := by linarith [small.1]
  have ce := (mul_pos l p).trans_le q.1
  have he := (mul_pos l b).trans_le k.1
  have fit : heat u Λ < 50 * electrons u Λ := by
    have d := mul_le_mul_of_nonneg_right small.2 p.le
    linarith only [k.2,mul_le_mul_of_nonneg_left m z.le,q.1,d,p]
  have pb : 0 < preparation v tol := mul_pos (by norm_num) (mul_pos z p)
  have f : 16.398 * (50 * electrons u Λ) < 17589 * released v Λ a.p P u 10 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left q.2 (by norm_num : (0:ℝ) ≤ 50))
      (by norm_num : (0:ℝ) ≤ 16.398)) ((lt_div_iff₀ pb).mp g)
  exact ⟨electrons_int tr,heat_int tr,ce,he,fit,(lt_div_iff₀ (by positivity)).mpr f,
    (lt_div_iff₀ he).mpr ((mul_lt_mul_of_pos_left fit (by norm_num)).trans f)⟩

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
