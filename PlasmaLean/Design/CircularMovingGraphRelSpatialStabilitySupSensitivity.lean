/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupCylinder

/-! # Local sensitivity to the electric field and to phase errors -/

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


/-- Constants controlling the strong deviation from a prescribed homogeneous cell.
The comparison is independent of both the magnetic field and the angular mesh. -/
structure Sensitivity (G : ℝ → Cell → Cell) (ρ C L : ℝ) (Y : Pulse.Exterior.Profile)
    (q : Fin 6 → ℝ) (K W : ℝ) : Prop where
  nonneg : 0 ≤ K
  pos : 0 ≤ W
  collision : ∀ {u v : Cell} {δ : ℝ} (t : ℝ),
    Box C u → Box C v → confined L u → confined L v →
    0 ≤ δ → Close u v δ → Close (G t u) (G t v) ((K-|ρ|)*δ)
  force : ∀ t E y, |Pulse.Exterior.electric Y q t E y| ≤ W * ‖E‖

theorem Benchmark.sensitivity (d : Benchmark G ρ A C L Y V)
    (p : 0 ≤ C) (s : Stable G) (q : Fin 6 → ℝ) :
    ∃ K W, Sensitivity G ρ C L Y q K W := by
  obtain ⟨D,x,h⟩ := s C L p
  choose F c using fun i => ((d.compact i).fderiv ℝ).exists_bound_of_continuous
    ((d.smooth i).continuous_fderiv (by simp))
  refine ⟨D+|ρ|,‖F‖*‖q‖,by positivity,by positivity,?_,?_⟩
  · rw [add_sub_cancel_right]
    exact h
  intro t E y
  unfold Pulse.Exterior.electric
  rw [← Real.norm_eq_abs]
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg
    ((c _ _).trans ((le_abs_self _).trans (norm_le_pi_norm F y.1)))
    (mul_le_mul_of_nonneg_right (norm_le_pi_norm q y.1) (norm_nonneg _))
    (by positivity) (by positivity)

theorem Sensitivity.local_cost (r : Sensitivity G ρ C L Y q K W)
    (d : Benchmark G ρ A C L Y V) (s : PhaseRoom A C L f)
    (w : Window b J Y χ)
    (m : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (H : Flight.Field)
    (a : Mild.Source q T ρ M N P G) (h : ∀ i, Measurable (rate i)) (δ : ℝ)
    (p : 0 ≤ U) (u : Tracks b J A l U f V) (e : FieldBound b J A l E D)
    (t : ℝ) (ht : t ∈ Ioo 0 A) :
    let z := w.test.density
    let j := (Pulse.stream_test m q D H w.smooth w.compact pm).density
    LocalBound (ball b (J-t)) ((K*U+W*E)*Real.exp (l*t))
      (Pulse.residual a h δ f z j t) := by
  intro z j
  have ht' := Ioo_subset_Icc_self ht
  rw [LocalBound.fibres measurableSet_ball]
  filter_upwards [Pulse.Exterior.residual_eq a h m pm D H δ f w.smooth w.compact
    d.smooth d.radial t,u t ht',s.fibres ht'] with x g i y hx
  have jx := w.agrees t x (ball_subset_ball (sub_le_self J ht.1.le) hx)
  have c := r.collision t y.1 (d.box t ht') y.2 (d.cap t ht') (by positivity) (i hx)
  filter_upwards [g jx,d.ode t ht,i hx,c] with v g' h' i' c'
  rw [g',h']
  let F := Pulse.Exterior.electric Y q t (D.val t x) v
  let X := atPoint (f t) x
  rw [show G t X v - ρ*X v - (G t (V t) v - ρ*V t v + F) =
    G t X v - G t (V t) v - ρ*(X v-V t v) - F by ring]
  apply (abs_sub ..).trans
  have k := (r.force t (D.val t x) v).trans (mul_le_mul_of_nonneg_left (e t ht' x hx) r.pos)
  have q₁ := abs_sub (G t X v-G t (V t) v) (ρ*(X v-V t v))
  rw [abs_mul] at q₁
  apply (add_le_add q₁ k).trans
  have q₂ := mul_le_mul_of_nonneg_left i' (abs_nonneg ρ)
  dsimp [X]
  linarith only [q₂,c']

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
