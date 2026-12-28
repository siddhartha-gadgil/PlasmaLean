/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupBenchmark

/-! # Local bounds on phase cylinders and momentum fibres -/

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


variable {Z : Set Space} {x : Total} {v : Cell}

theorem LocalBound.fibres (k : MeasurableSet Z) :
    LocalBound Z B x ↔ ∀ᵐ w : Space, w ∈ Z → ∀ᵐ y ∂Species.μ, |x (w,y)| ≤ B := by
  have e : MeasurableSet {z | z.1 ∈ Z → |x z| ≤ B} := by
    simp only [imp_iff_not_or]
    change MeasurableSet ((Prod.fst ⁻¹' Z)ᶜ ∪ {z | |x z| ≤ B})
    apply MeasurableSet.union (k.preimage measurable_fst).compl
    simp only [← Real.norm_eq_abs]
    exact measurableSet_le (Lp.stronglyMeasurable x).measurable.norm measurable_const
  unfold LocalBound
  rw [Measure.ae_prod_iff_ae_ae e]
  constructor
  · intro h
    exact h.mono fun _ w j => w.mono fun _ a => a j
  intro h
  filter_upwards [h] with w j
  by_cases m : w ∈ Z
  · exact (j m).mono fun _ d _ => d
  exact Eventually.of_forall fun _ t => False.elim (m t)

def ZoneClose (Z : Set Space) (B : ℝ) (x : Total) (v : Cell) :=
  ∀ᵐ w : Space, w ∈ Z → Close (atPoint x w) v B

theorem Window.close_iff (w : Window b J Y χ) (d : ⇑v =ᵐ[Species.μ] value Y t)
    (k : MeasurableSet Z) (j : Z ⊆ ball b J) :
    ZoneClose Z B x v ↔ LocalBound Z B (x-w.test.density t) := by
  rw [LocalBound.fibres k]
  have e : ∀ᵐ z : Space, z ∈ Z → ∀ᵐ y ∂Species.μ,
      (x-w.test.density t) (z,y) = atPoint x z y-v y := by
    filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_sub x (w.test.density t)),
      Measure.ae_ae_of_ae_prod (w.test.density_ae t),RelFiber.curry_ae ENNReal.one_ne_top x]
      with z s r c hz
    filter_upwards [s,r,c,d] with y a i o g
    change atPoint x z y = x (z,y) at o
    rw [a,Pi.sub_apply,i,o,g]
    exact congrArg (x (z,y)-·) ((w.agrees t z (j hz) y.1 y.2).eq_of_nhds)
  constructor
  · intro h
    filter_upwards [h,e] with z s a hz
    filter_upwards [s hz,a hz] with y d i
    rwa [i]
  intro h
  filter_upwards [h,e] with z s a hz
  filter_upwards [s hz,a hz] with y d i
  rwa [← i]

def Tracks (b : Space) (J A l U : ℝ) (f : ℝ → Total) (V : ℝ → Cell) :=
  ∀ t ∈ Icc 0 A, ZoneClose (ball b (J-t)) (U*Real.exp (l*t)) (f t) (V t)

def FieldBound (b : Space) (J A l E : ℝ) (D : Flight.Field) :=
  ∀ t ∈ Icc 0 A, ∀ x ∈ ball b (J-t), ‖D.val t x‖ ≤ E*Real.exp (l*t)

structure PhaseRoom (A C L : ℝ) (f : ℝ → Total) : Prop where
  box : ∀ t ∈ Icc 0 A, Box C (f t)
  cap : ∀ t ∈ Icc 0 A, ∀ᵐ z ∂ν, z.2.2 ∉ closedBall (0:Space) L → f t z = 0

theorem PhaseRoom.fibres (u : PhaseRoom A C L f) (ht : t ∈ Icc 0 A) :
    ∀ᵐ z : Space, Box C (atPoint (f t) z) ∧ confined L (atPoint (f t) z) := by
  filter_upwards [Measure.ae_ae_of_ae_prod (u.box t ht),
    Measure.ae_ae_of_ae_prod (u.cap t ht),RelFiber.curry_ae ENNReal.one_ne_top (f t)]
    with z i o d
  constructor
  · filter_upwards [i,d] with y k e
    change atPoint (f t) z y = f t (z,y) at e
    rwa [e]
  filter_upwards [o,d] with y k e
  change atPoint (f t) z y = f t (z,y) at e
  rwa [e]

theorem Window.tracks_iff (w : Window b J Y χ) (u : Benchmark G ρ A C L Y V) :
    Tracks b J A l U f V ↔ Bound b J A l U (fun t => f t-w.test.density t) :=
  forall_congr' fun t => forall_congr' fun ht =>
    w.close_iff (u.agrees t ht) measurableSet_ball (ball_subset_ball (sub_le_self J ht.1))

theorem PhaseRoom.prior (u : PhaseRoom A C L f) (p : 0 ≤ l)
    (d : Benchmark G ρ A C L Y V) (b : Space) (J : ℝ) :
    Tracks b J A l |C| f V := by
  intro t ht
  filter_upwards [u.fibres ht] with z s _
  filter_upwards [s.1,d.box t ht] with y h k
  apply le_trans _ (le_mul_of_one_le_right (abs_nonneg C)
    (Real.one_le_exp (mul_nonneg p ht.1)))
  exact (abs_le.mpr (show -C ≤ atPoint (f t) z y-V t y ∧
    atPoint (f t) z y-V t y ≤ C by constructor <;> linarith [h.1,h.2,k.1,k.2])).trans
    (le_abs_self _)

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
