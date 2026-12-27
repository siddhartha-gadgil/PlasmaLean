/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedPrincipal

/-! # Strong convergence of the two-point principal term -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Absorption

open Planar Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal

variable {T η P L : ℝ} {S : Set Y} {W W' : ℝ → Y × Y → ℝ}
    {V : ℝ → Y → Y} {U Q : ℝ → Y → ℝ}

theorem paired_integral_limit {F : ℕ → ℝ → Y × Y → ℝ} {G : ℝ → Y × Y → ℝ}
    (m : ∀ i, Integrable (Function.uncurry (F i)) ((volume.restrict (Ioc 0 T)).prod volume))
    (l : Integrable (Function.uncurry G) ((volume.restrict (Ioc 0 T)).prod volume))
    (z : Tendsto (fun i => ∫ t in Ioc 0 T, ∫ x, |F i t x - G t x|) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ t in Ioc 0 T, ∫ x, F i t x) atTop
      (𝓝 (∫ t in Ioc 0 T, ∫ x, G t x)) := by
  apply tendsto_sub_nhds_zero_iff.mp
  refine squeeze_zero_norm (a:=fun i => ∫ t in Ioc 0 T, ∫ x, |F i t x - G t x|) ?_ z
  intro i
  have h := abs_integral_le_integral_abs
    (μ:=(volume.restrict (Ioc 0 T)).prod volume)
    (f:=fun y : ℝ × Y × Y => F i y.1 y.2 - G y.1 y.2)
  have j := (integral_sub (m i) l).trans
    (congrArg₂ (· - ·) (integral_prod _ (m i)) (integral_prod _ l))
  rw [Real.norm_eq_abs]
  exact ((congrArg abs j).symm.le.trans h).trans_eq (integral_prod _ ((m i).sub l).abs)

namespace Test

variable (a : Test T η P L S W W')
include a

theorem principal_l1 {F G : ℕ → ℝ → Y → ℝ} (p : 0 ≤ T) (α : ℝ)
    (v : Confined T V) (u : Confined T U) (q : Confined T Q)
    (f : ∀ j, Confined T (F j)) (g : ∀ j, Confined T (G j))
    (m : Tendsto (fun j => ∫ t in Ioc 0 T, ∫ y in S, |F j t y - U t y|) atTop (𝓝 0))
    (n : Tendsto (fun j => ∫ t in Ioc 0 T, ∫ y in S, |G j t y - Q t y|) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ t in Ioc 0 T, ∫ x,
      |principal α η (W t) (W' t) (V t) (F j t) (G j t) x -
        principal α η (W t) (W' t) (V t) (U t) (Q t) x|) atTop (𝓝 0) := by
  let A := fun t x => |adjoint α η (W t) (W' t) (V t) x|
  let B := fun t x => |W t x|
  let J := fun j t x => A t x * |increment η (fun y => F j t y-U t y) x|
  let K := fun j t x => B t x * |increment η (fun y => G j t y-Q t y) x|
  have d : Confined T A := (a.confined_adjoint α v).through continuous_abs
  have e : Confined T B := (Confined.joint_cont a.continuous).through continuous_abs
  have r : ∀ t ∈ Icc 0 T, ∀ x ∉ S ×ˢ S, A t x = 0 :=
    fun t ht x hx => by simp only [A,a.adjoint_off α (V t) ht x hx,abs_zero]
  have s : ∀ t ∈ Icc 0 T, ∀ x ∉ S ×ˢ S, B t x = 0 :=
    fun t ht x hx => by simp only [B,(a.off t ht x hx).1,abs_zero]
  have pe := (a.band 0 ⟨le_rfl,p⟩).width
  have j := paired_abs_limit a.compact d r pe (fun i => (f i).sub u) m
  have k := paired_abs_limit a.compact e s pe (fun i => (g i).sub q) n
  have z := j.add k
  rw [zero_add] at z
  have l (i : ℕ) : Integrable (Function.uncurry (J i))
      ((volume.restrict (Ioc 0 T)).prod volume) :=
    paired_abs_integrable a.compact d r η ((f i).sub u)
  have o (i : ℕ) : Integrable (Function.uncurry (K i))
      ((volume.restrict (Ioc 0 T)).prod volume) :=
    paired_abs_integrable a.compact e s η ((g i).sub q)
  refine paired_control (H:=fun i t x => J i t x + K i t x)
    (fun i => (a.principal_integrable α v (f i) (g i)).sub
      (a.principal_integrable α v u q))
    (fun i => (l i).add (o i)) (fun i t => principal_difference α η _ _ _ _ _ _ _) ?_
  apply z.congr
  intro i
  exact (congrArg₂ (· + ·) (integral_prod _ (l i)).symm (integral_prod _ (o i)).symm).trans
    ((integral_add (l i) (o i)).symm.trans (integral_prod _ ((l i).add (o i))))

end Test

end Absorption
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
