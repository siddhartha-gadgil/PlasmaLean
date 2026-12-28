/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityReadings
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityLaunch

/-! # Actual launch readings in each occupied pressure region -/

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

open Rel.Transfer PhotonCost

def electrons (u : ℝ → Space → Cell) (Λ : ℝ) :=
  (∫ z, rawCount (u 0 z) 2) / Λ^3

def heat (u : ℝ → Space → Cell) (Λ : ℝ) :=
  (∫ z, cellHeat (u 0 z)) / Λ^3

theorem Compared.costs {n : ℝ} {z : Rel.Kernel.Zone a c n}
    (cfg : Settings s P M P' L c) (h : (inventory z).Cover M P') {w : Cell}
    (k : ∀ᵐ y ∂Species.μ, y.2 ∉ closedBall (0:Space) L → w y = 0)
    (a : Compared tol ((inventory z).cell 0) w) :
    rel tol n (rawCount w 2) ∧ rel tol (n*z.thermal 0) (cellHeat w) := by
  have t : (0:ℝ) ∈ Icc 0 10 := by norm_num
  have g := (cfg.ref h le_rfl).cap _ t
  constructor
  · have e : Measurements z ((inventory z).cell 0) 0 := (inventory z).test t
    rw [← e.electron t]
    simpa only [rel,rawCount,mul_one] using
      a.slot g k 2 (continuous_const (y:=(1:ℝ))) (fun _ => zero_le_one)
  rw [← cellHeat_inventory z]
  unfold rel cellHeat
  rw [Finset.mul_sum,Finset.mul_sum]
  have j := fun i : Fin 4 => a.slot g k i.castSucc.castSucc
    (shellK_smooth (masses_pos i.castSucc.castSucc)).continuous (shellK_nonneg _)
  exact ⟨Finset.sum_le_sum fun i _ => (j i).1,Finset.sum_le_sum fun i _ => (j i).2⟩

theorem electrons_int (tr : Traced r u) :
    Integrable (fun z => rawCount (u 0 z) 2) := by
  simpa only [rawCount,mul_one] using launch_int tr 2 (contDiff_const (c:=(1:ℝ)))

theorem heat_int (tr : Traced r u) :
    Integrable (fun z => cellHeat (u 0 z)) := by
  apply integrable_finsetSum
  exact fun i _ => launch_int tr i.castSucc.castSucc (shellK_smooth (masses_pos i.castSucc.castSucc))

theorem heat_nonneg (tr : Traced r u) (pl : 0 < Λ) : 0 ≤ heat u Λ := by
  apply div_nonneg _ (pow_nonneg pl.le 3)
  apply integral_nonneg
  intro z
  apply Finset.sum_nonneg
  intro i _
  apply integral_nonneg_of_ae
  filter_upwards [species_ae (tr.box 0 z) i.castSucc.castSucc] with p h
  exact mul_nonneg h.1 (shellK_nonneg _ _)

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
