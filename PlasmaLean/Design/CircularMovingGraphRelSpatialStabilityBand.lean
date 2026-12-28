/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityMean

/-! # Three simultaneous SI profile margins under a local integral bound -/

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

open SI.System

def bandCost (F : ℝ) := max profileCost (profileLimit F + 20)

theorem bandCost_pos (F : ℝ) : 0 < bandCost F := lt_max_of_lt_left profileCost_pos

/-- The only input here on an annulus is an integrated discrepancy
budget. In the omitted collar the discrepancy carries weight one. -/
theorem Mean.band {Z : Set Space} {n : ℝ} (w : Rel.Kernel.Zone a c n)
    (h : Mean Z (gap v Λ x y u t) (bandCost F)) (md : MeasurableSet Z)
    (sub : Z ⊆ Dilation.back (SI.light*Λ) ⁻¹' W)
    (th : Spatial.Thermal σ a.p P u) (ht : t ∈ Retain.I)
    (size : σ.maxCount ≤ F) (i : PulseSpecies)
    (pn : n*w.number i t ∈ Icc 0.3 1) (pt : w.temperature i t ∈ Icc 0 20)
    (sg : ∀ z ∈ Z, gap v Λ x y u t z = ‖Operation.restore u t z - (inventory w).cell t‖ ∨
        gap v Λ x y u t z = 1) :
    let m := σ.meter.profile t i
    10^20*(n*w.number i t) - 5*10^18 ≤ m.density Z ∧ w.temperature i t-0.25 ≤ m.temperature Z ∧
      m.temperature Z ≤ w.temperature i t+0.25 := by
  have b := profile_bound sub size le_rfl ht i
  apply h.margins b pn.1 pt
  filter_upwards [b.bounded,ae_restrict_mem md] with z e dz
  rcases sg z dz with a|a
  · rw [a]
    have l := profile_point th ht w i z
    have g := mul_le_mul_of_nonneg_right (le_max_left profileCost (profileLimit F + 20))
      (norm_nonneg (Operation.restore u t z - (inventory w).cell t))
    exact ⟨l.1.trans g,l.2.1.trans g,l.2.2.trans g⟩
  rw [a,mul_one,sub_zero]
  have j : profileLimit F + 20 ≤ bandCost F := le_max_right ..
  refine ⟨(norm_sub_le ..).trans ?_,e.2.1.trans (by linarith only [j]),
    (norm_sub_le ..).trans ?_⟩
  · rw [Real.norm_of_nonneg (show 0 ≤ n*w.number i t by linarith [pn.1])]
    linarith only [j,pn.2,e.1]
  have k : 0 ≤ n*w.number i t := by linarith [pn.1]
  rw [Real.norm_of_nonneg (mul_nonneg k pt.1)]
  linarith only [j,e.2.2,mul_le_mul pn.2 pt.2 pt.1 zero_le_one]

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
