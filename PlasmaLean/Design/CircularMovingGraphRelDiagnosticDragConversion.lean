/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragAggregate

/-! # Strictly positive conversion inventory and the measured contrast -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace Diagnostic

open ReactionLaw PlasmaLean.Contract

variable {k r n l u t : ℝ}

/-- At positive pulse times the source lower bound enforces a positive
fast population, including before the two-second diagnostic window. -/
theorem Band.strict (b : Band k t n r) (p : 0 < k) (q : 0 < t) : 0 < n := by
  have z : 0 < Rel.Diagnostic.span 3 (t/k) := by
    refine div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr ?_)) (by norm_num)
    exact neg_neg_of_pos (by positivity)
  exact (mul_pos (mul_pos p z) b.pos).trans_le ((le_div_iff₀ b.pos).mp b.bounds.1)

theorem conversion_counts (a : 0 < n) (m : Relative 0.07 n l) (v : Relative 0.07 n u) :
    0 < u ∧ l < 1.151 * u := by
  constructor <;> linarith only [a,m.bounds.2,v.bounds.1]

variable {τ b c a ρ H h δ e Bmax η minD Z F : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {α : Fin 6 → ℝ} {draw : ℝ≥0}
    {w : Sample d x y a α draw} {D : Set Space}


/-- The pulsed physical solution, on any positive protected observation set.
The two instruments may have different energy reconstruction and relative
count errors, at an arbitrary common positive normalization. -/
theorem conversion_contrast (s : Whole w ρ H h δ e Bmax η minD Z F)
    (ht : t ∈ Ioc 0 (a^2*10))
    (m : MeasurableSet D) (sub : D ⊆ shielded d w.Λ (a^2)) (pos : 0 < volume.real D)
    {E₁ E₂ : Space → Space → ℝ} (me₁ : ∀ z, Measurable (E₁ z))
    (me₂ : ∀ z, Measurable (E₂ z))
    (u₁ : ∀ z x, |E₁ z x - shellK Collision.A x| ≤ 200)
    (u₂ : ∀ z x, |E₂ z x - shellK Collision.A x| ≤ 200)
    (cal : 0 < k) :
    let f := ReactionLaw.distribution (a^2) w.run.cells t
    Relative 0.07 (k * ∫ z in D, detected (threshold 350 (E₁ z)) (f z)) l →
    Relative 0.07 (k * ∫ z in D, detected (threshold 1500 (E₂ z)) (f z)) u →
    0 < u ∧ l < 1.151 * u := by
  intro f v₁ v₂
  have p := pow_pos s.exterior.protected_pulse.scale 2
  have h₀ : t ∈ Icc 0 (a^2*10) := ⟨ht.1.le,ht.2⟩
  obtain ⟨j,g⟩ := threshold_pair w.run p h₀ m sub me₁ u₁
  have w₂ := (threshold_pair w.run p h₀ m sub me₂ u₂).2
  dsimp only at j g w₂
  unfold f at v₁ v₂
  rw [j,g] at v₁
  rw [w₂] at v₂
  exact conversion_counts (mul_pos cal
    ((observe w.run p w.hc w.hq h₀ m sub pos).2.strict p ht.1)) v₁ v₂

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
