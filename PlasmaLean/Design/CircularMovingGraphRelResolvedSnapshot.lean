/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedFieldOff

/-! # Pointwise representatives of the weak electromagnetic solution on quiet open sets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c e M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x e M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

/-- A single open set on which every field snapshot agrees with the
unsmoothed magnetic equilibrium, including both time endpoints. -/
def shield (v : Device τ β) (W : Set Space) (w Λ : ℝ) :=
  (cthickening 23 (modified v W w Λ))ᶜ

def shieldInner (v : Device τ β) (W : Set Space) (w Λ : ℝ) :=
  expand Λ (inside v) ∩ shield v W w Λ

theorem shield_open : IsOpen (shield v W w Λ) := isClosed_cthickening.isOpen_compl

theorem shieldInner_open : IsOpen (shieldInner v W w Λ) :=
  (v.v.dom.oi.preimage (show Continuous (fun x : Space => Λ⁻¹ • x) by fun_prop)).inter shield_open

theorem shield_out (h : a ∈ shield v W w Λ) {r : ℝ} (p : r ≤ 23) :
    a ∉ cthickening r (modified v W w Λ) :=
  fun i => h (cthickening_mono p _ i)

namespace BalancedPulse
variable (d : BalancedPulse b W S w Λ L F hi rate)

/-- Choose the pointwise values on the common open set, without
changing the L² Maxwell state. -/
def snapshot (t : ℝ) : Space → Fiber :=
  (shield v W w Λ).piecewise (MaxwellGroup.magnetic ∘ Traces.physical v w Λ)
    (forced (field v d.width d.length) (fun s => -d.evolution.J s) t)

def electricAt (t : ℝ) := readE ∘ d.snapshot t

def magneticAt (t : ℝ) := (readB ∘ d.snapshot t) + (v.H ∘ Dilation.back Λ)

theorem snapshot_ae (cover : Covers b y) (g : d.evolution.Traced z)
    (sg : Sample.Singular L rate) {t : ℝ} (ht : t ∈ Icc 0 10) :
    d.snapshot t =ᵐ[volume] forced (field v d.width d.length) (fun s => -d.evolution.J s) t := by
  filter_upwards [d.field_quiet_ae cover g sg ht] with p f
  rw [snapshot]
  by_cases i : p ∈ shield v W w Λ
  · rw [piecewise_eq_of_mem _ _ _ i]
    exact (f (shield_out i (by linarith [ht.2]))).symm
  rw [piecewise_eq_of_notMem _ _ _ i]

theorem quiet_fields (t : ℝ) (h : a ∈ shield v W w Λ) :
    d.electricAt t a = 0 ∧ d.magneticAt t a = LaunchStress.magnetic v w Λ a := by
  simp only [electricAt,magneticAt,Function.comp_apply,snapshot,Pi.add_apply,
    piecewise_eq_of_mem _ _ _ h,read_electric,read_magnetic]
  exact ⟨trivial,rfl⟩

theorem unchanged (t : ℝ) :
    EqOn (d.magneticAt t) (v.v.field v.H ∘ Dilation.back Λ) (shield v W w Λ) := by
  intro a i
  have s := (away_modified (shield_out i (by norm_num : (13:ℝ) ≤ 23)) a
    (mem_closedBall_self (by norm_num))).2
  exact (d.quiet_fields t i).2.trans (d.initial.off a s).1

end BalancedPulse

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
