/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarReadout

/-! # Three-dimensional current convergence along the entire sequence -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}
open Rel.Transfer (Sensors)
open Fields MaxwellGroup RelJump CoilControl
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open Pulse.Discrepancy.Comparison SheetRun
open PlanarCap (insidePlane)
open scoped NNReal

variable {amp Λ δ ε : ℕ → ℝ} {k : ℕ → MaxwellGroup.Kernel}
    {s : Sensors} {T₀ P₀ R₀ N Q τ b c : ℝ} {p₀ : 0 ≤ T₀}
    {meas : ∀ i, Measurable (angle i)}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9} {q : AnglePoint}

open PlanarCap Pulse
open Rel.Transfer.Sensors (shift)
variable {p : Space} {I O : Set Space} {B : ℝ → Space} {α : Fin 6 → ℝ}
    {d₀ : 0 ≤ par.A+T₀*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F} {S C₀ : ℝ}

variable {r : ∀ n, StoppedRun w.v w.H x y e T₀ p₀ par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
      (Λ n) (k n) meas (δ n) (amp n)}
    {u : Realization T e M P D Z L w.a.p par angle B l r₀}

open Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell

theorem Expanding.gap_subseq (ex : Expanding r ε α S M P)
    (m : Marked w p I O) {a : Coordinates} {v n : Space}
    (row : ∀ y, a.O y 1 = ⟪y,v⟫) (axis : ∀ y, a.axial y = ⟪y,n⟫)
    (ref : SheetRun.Ready r p 0 I O a u)
    (pair : PressureStep x y l r₀) (short : T ∈ Ioo 0 S) (ten : T ≤ 10)
    (length : 2*T+2 ≤ Z) {J : Set Space} (compact : IsCompact J)
    (wide : ∀ x ∈ J, |⟪x,n⟫| + T ≤ Z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => projectedGap e L T J (Λ (φ k) • p) v n (r (φ k)).f
        (normalCurrent u)) atTop (𝓝 0) := by
  obtain ⟨G,z,g,sample,ι,mono,bulk⟩ := ex.bulk m ref pair short ten length
  refine ⟨z ∘ ι,sample.mono.comp mono,?_⟩
  let A (k) := centeredPhase (fun n => (r n).time) G (mark Λ p) z (ι k)
  let Y := Plane.phases u a
  have b : ∀ i, Flat.Bulk T L J (fun k y => A k i y - Y i y) :=
    (bulk J compact (fun x h => by rw [axis]; exact wide x h)).2
  have fin := Plane.finite_phase u a compact T L
  have j (k) : FinitePhase T L J (A k) := fun i =>
    (((b i).int k).add (fin i)).congr (.of_forall fun _ => sub_add_cancel _ _)
  apply squeeze_zero' (.of_forall (fun _ => integral_nonneg (fun _ =>
    integral_nonneg (fun _ => abs_nonneg _)))) _ (vector_limit fin b e)
  obtain ⟨t,h₁,h₂⟩ := exists_between short.2
  filter_upwards [(sample.mono.comp mono).tendsto_atTop.eventually
    (ex.reach t h₂)] with k hk
  have l := gap_le sample (k := ι k) (h₁.trans_le hk) compact a row axis u (j k)
  rw [mark_eq] at l
  exact l

private theorem full_limit {f : ℕ → ℝ}
    (sub : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ,
      StrictMono ψ ∧ Tendsto (fun k => f (φ (ψ k))) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ pos
  by_contra bad
  obtain ⟨φ,m,w⟩ := extraction_of_frequently_atTop (not_eventually.mp bad)
  obtain ⟨ψ,_,l⟩ := sub φ m
  obtain ⟨k,h⟩ := (Metric.tendsto_nhds.mp l δ pos).exists
  exact w (ψ k) h

/-- Local strong L¹ convergence of the actual inner longitudinal
conduction current on a fixed spatial patch in stretched coordinates.
The statement uses all runs in the sequence, and is independent of
the choice of realization within the supplied column data. -/
theorem Expanding.inner_gap (ex : Expanding r ε α S M P)
    (short : T ∈ Ioo 0 S) (ten : T ≤ 10)
    (length : 2*T+2 ≤ Z) {J : Set Space} (compact : IsCompact J)
    (wide : ∀ x ∈ J, |⟪x,outward w.Ψ w.i q⟫| + T ≤ Z)
    (u : Realization T e M P D Z L w.a.p par angle
      (step (components w.Ψ w.i w.v.F q) (components w.Ψ w.i w.v.G q))
      (plasmaSeed x e) (plasmaSeed y e)) :
    Tendsto (fun k => projectedGap e L T J (Λ k • movedPoint w.Ψ w.i q)
      (secondAxis w.Ψ w.i q) (outward w.Ψ w.i q) (r k).f (normalCurrent u))
        atTop (𝓝 0) := by
  refine full_limit fun φ h => ?_
  have seq := ex.subseq h
  obtain ⟨a,row,axis,ref⟩ := inner_ready (Λ := Λ ∘ φ) (δ := δ ∘ φ) (amp := amp ∘ φ)
    (k := k ∘ φ) (fun n => r (φ n)) seq.settings seq.cx seq.cy ten u
  exact seq.gap_subseq (mark_inner w q) row axis ref (.inl ⟨rfl,rfl⟩)
    short ten length compact wide

/-- Local strong L¹ convergence of the actual outer longitudinal
conduction current on a fixed spatial patch in stretched coordinates.
The statement uses all runs in the sequence, and is independent of
the choice of realization within the supplied column data. -/
theorem Expanding.outer_gap (ex : Expanding r ε α S M P)
    (short : T ∈ Ioo 0 S) (ten : T ≤ 10)
    (length : 2*T+2 ≤ Z) {J : Set Space} (compact : IsCompact J)
    (wide : ∀ x ∈ J, |⟪x,outward w.Ψ w.o q⟫| + T ≤ Z)
    (u : Realization T e M P D Z L w.a.p par angle
      (step (components w.Ψ w.o w.v.G q) (components w.Ψ w.o (w.H+w.v.correction.Y) q))
      (plasmaSeed y e) (vacuumSeed (charges e))) :
    Tendsto (fun k => projectedGap e L T J (Λ k • movedPoint w.Ψ w.o q)
      (secondAxis w.Ψ w.o q) (outward w.Ψ w.o q) (r k).f (normalCurrent u))
        atTop (𝓝 0) := by
  refine full_limit fun φ h => ?_
  have seq := ex.subseq h
  obtain ⟨a,row,axis,ref⟩ := outer_ready (Λ := Λ ∘ φ) (δ := δ ∘ φ) (amp := amp ∘ φ)
    (k := k ∘ φ) (fun n => r (φ n)) seq.settings seq.cy ten u
  exact seq.gap_subseq (mark_outer w q) row axis ref (.inr ⟨rfl,rfl⟩)
    short ten length compact wide

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
