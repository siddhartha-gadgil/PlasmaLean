/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedUpper
public import PlasmaLean.Design.CircularMovingGraphRelColumnEnergyFinal

/-! # Moving two-point weights supported on a compact phase region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace Absorption

/-- A test family for the two-point entropy inequality. Its spatial
derivatives are controlled jointly on the closed time interval. -/
structure Test (T η P L : ℝ) (S : Set Y) (W W' : ℝ → Y × Y → ℝ) : Prop where
  compact : IsCompact S
  off : ∀ t ∈ Icc 0 T, ∀ x ∉ S ×ˢ S, W t x = 0 ∧ W' t x = 0
  center : ∀ t ∈ Icc 0 T, ∀ x, W t x ≠ 0 ∨ W' t x ≠ 0 → η ≤ min ‖x.1.2‖ ‖x.2.2‖
  band : ∀ t ∈ Icc 0 T, Band η P L (W t)
  terminal : ∀ x, W T x = 0
  smooth : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (W t)
  time : ∀ x t, HasDerivAt (fun s => W s x) (W' t x) t
  continuous : Continuous (Function.uncurry W)
  continuous_dt : Continuous (Function.uncurry W')
  gradient : Continuous (Function.uncurry (fun t => fderiv ℝ (W t)))
  lap : Continuous (Function.uncurry (fun t => pairedAngular (W t)))

variable {T η P L : ℝ} {S : Set Y} {W W' : ℝ → Y × Y → ℝ}
    {V : ℝ → Y → Y} {U Q D : ℝ → Y → ℝ}

namespace Test

variable (a : Test T η P L S W W')
include a

theorem support {t : ℝ} (h : t ∈ Icc 0 T) : tsupport (W t) ⊆ S ×ˢ S :=
  closure_minimal (fun x hx => by_contra fun y => hx (a.off t h x y).1)
    (a.compact.prod a.compact).isClosed

theorem confined_adjoint (α : ℝ) (v : Confined T V) :
    Confined T (fun t => adjoint α η (W t) (W' t) (V t)) := by
  have j : Confined T (fun t => fderiv ℝ (W t)) :=
    ⟨a.gradient.measurable,fun _ k => ⟨_,(isCompact_Icc.prod k).image a.gradient,
      fun t ht x hx => mem_image_of_mem _ (show (t,x) ∈ Icc (0:ℝ) T ×ˢ _ from ⟨ht,hx⟩)⟩⟩
  have d : Confined T (fun t => pairedDrift (V t)) :=
    (v.pull continuous_fst).pair (v.pull continuous_snd)
  have m := (j.pair d).through
    (show Continuous (fun z : ((Y × Y) →L[ℝ] ℝ) × (Y × Y) => z.1 z.2) by fun_prop)
  have c : Continuous (fun x : Y × Y => coefficient α η x.1) :=
    (softRate_smooth _ _).continuous.comp continuous_fst.snd
  exact ((Confined.joint_cont a.continuous_dt).add m).add
    ((Confined.spatial c).mul (Confined.joint_cont a.lap))

theorem adjoint_off (α : ℝ) (V : Y → Y) {t : ℝ} (h : t ∈ Icc 0 T)
    (x : Y × Y) (e : x ∉ S ×ˢ S) :
    adjoint α η (W t) (W' t) V x = 0 := by
  have j : x ∉ tsupport (W t) := fun l => e (a.support h l)
  simp [adjoint,(a.off t h x e).2,fderiv_of_notMem_tsupport ℝ j,angular_off j]

theorem principal_confined (α : ℝ) (v : Confined T V) (u : Confined T U)
    (q : Confined T Q) :
    Confined T (fun t => principal α η (W t) (W' t) (V t) (U t) (Q t)) :=
  ((a.confined_adjoint α v).mul ((u.increment_pair η).radial_scale
    (radius_smooth η).continuous (radius_pos η) phi_smooth)).add
    ((Confined.joint_cont a.continuous).mul ((q.increment_pair η).through continuous_abs))

end Test

end Absorption

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
