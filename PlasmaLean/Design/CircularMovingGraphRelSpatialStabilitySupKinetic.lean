/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupSensitivity

/-! # Jump-uniform kinetic comparison on a backward light cone -/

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

open Pulse SheetRun
namespace Stability

namespace Supremum

open Rel.Kernel Rel.Kernel.Local

variable {x₀ : Total} {T ρ P M N R J δ l B : ℝ}
    {G : ℝ → Cell → Cell} {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {D H : Flight.Field} {a : Mild.Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {χ : Pulse.Weight} {Y : Pulse.Exterior.Profile} {V : ℝ → Cell}
    {b : Space} {t : ℝ} {f g : ℝ → Total}

variable {A L I E K W U C : ℝ}


/-- Propagation from a local initial essential supremum, on every time prefix.
No spatial continuity of the data, magnetic smallness or lower mesh bound is required. -/
theorem Sensitivity.propagate (z : Sensitivity G ρ C L Y q K W)
    (d : Benchmark G ρ A C L Y V) (s : PhaseRoom A C L f)
    (r : Solves (Species.transport m q pm D H 1) (ρ+δ⁻¹) (a.gain h δ) x₀ T f)
    (pa : 0 ≤ A) (lt : A ≤ T) (pd : 0 < δ)
    (j : ZoneClose (ball b J) I (f 0) (V 0)) (e : FieldBound b J A l E D)
    (pi : 0 ≤ I) (u : I ≤ U) (pl : K < l) (w : K*U+W*E ≤ l*U) :
    Tracks b J A l U f V := by
  obtain ⟨χ,y⟩ := d.window b J
  let g := (Pulse.stream_test m q D H y.smooth y.compact pm).density
  have v : Continuous g := Pulse.Test.density_cont _
  have t := y.test.density_cont
  have zl := z.nonneg.trans pl.le
  have x := (y.tracks_iff d).mp (s.prior zl d b J)
  have k := (y.close_iff (d.agrees 0 ⟨le_rfl,pa⟩) measurableSet_ball (Subset.refl _)).mp j
  apply (y.tracks_iff d).mpr
  refine bootstrap pd (r.cont.sub t) (Pulse.Exterior.residual_cont r t v)
    (fun t ht => y.deviation r ⟨ht.1,ht.2.trans_le lt⟩) (k.mono u) ?_ x zl pl w
  intro X b₁ c
  exact z.local_cost d s y m pm H a h δ (pi.trans (u.trans b₁)) ((y.tracks_iff d).mpr c) e

/-- With exponential rate above the two response constants, the propagated error
has coefficient at most one on each of the two input errors. -/
theorem Sensitivity.kinetic (z : Sensitivity G ρ C L Y q K W)
    (d : Benchmark G ρ A C L Y V) (s : PhaseRoom A C L f)
    (r : Solves (Species.transport m q pm D H 1) (ρ+δ⁻¹) (a.gain h δ) x₀ T f)
    (pa : 0 ≤ A) (lt : A ≤ T) (pd : 0 < δ)
    (j : ZoneClose (ball b J) I (f 0) (V 0)) (e : FieldBound b J A l E D)
    (pi : 0 ≤ I) (pe : 0 ≤ E) (pl : K+W < l) :
    Tracks b J A l (I+E) f V := by
  have v := (le_add_of_nonneg_right z.pos).trans_lt pl
  refine z.propagate d s r pa lt pd j e pi (le_add_of_nonneg_right pe) v ?_
  linarith only [mul_le_mul_of_nonneg_right v.le pi,mul_le_mul_of_nonneg_right pl.le pe]

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
