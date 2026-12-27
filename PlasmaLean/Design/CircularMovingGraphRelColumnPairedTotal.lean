/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedTest
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedError
public import PlasmaLean.Design.CircularMovingGraphRelColumnEnergyTransferTime

/-! # Integrating a derivative-free angular majorant -/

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

variable {T η P L B α : ℝ} {S : Set Y} {W W' : ℝ → Y × Y → ℝ}
    {V : ℝ → Y → Y} {U Q D : ℝ → Y → ℝ} {C : ℝ → Fin 3 → Y → ℝ}

def total (T : ℝ) (g : ℝ → Y × Y → ℝ) := ∫ t in Ioc 0 T, ∫ x, g t x

def JointInt (T : ℝ) (g : ℝ → Y × Y → ℝ) : Prop :=
  Integrable (Function.uncurry g) ((volume.restrict (Ioc 0 T)).prod volume)

variable {f g : ℝ → Y × Y → ℝ}

theorem JointInt.add (a : JointInt T f) (b : JointInt T g) :
    JointInt T (fun t x => f t x + g t x) := Integrable.add a b

theorem JointInt.scale (a : JointInt T f) (r : ℝ) :
    JointInt T (fun t x => r * f t x) := Integrable.const_mul a r

theorem JointInt.total_add (a : JointInt T f) (b : JointInt T g) :
    total T (fun t x => f t x + g t x) = total T f + total T g := by
  unfold JointInt at a b
  unfold total
  exact (integral_prod _ (a.add b)).symm.trans ((integral_add a b).trans
    (congrArg₂ (· + ·) (integral_prod _ a) (integral_prod _ b)))

theorem total_scale (T r : ℝ) (f : ℝ → Y × Y → ℝ) :
    total T (fun t x => r * f t x) = r * total T f := by
  simp only [total,integral_const_mul]

theorem integral_upper
    (f : JointInt T (fun t => principal α η (W t) (W' t) (V t) (U t) (Q t)))
    (g : JointInt T (fun t x => W t x * |increment η (D t) x|))
    (i : JointInt T (fun t => Energy.primed α (W t) (U t)))
    (j : JointInt T W) (k : JointInt T (fun t => spinResidual η (W t) (C t))) (L B P : ℝ) :
    let F := fun t => upper α η L B P (W t) (W' t) (V t) (U t) (Q t) (D t) (C t)
    JointInt T F ∧
      total T F = total T (fun t => principal α η (W t) (W' t) (V t) (U t) (Q t)) +
        total T (fun t x => W t x * |increment η (D t) x|) +
          (197 * total T (fun t => Energy.primed α (W t) (U t)) +
            3 * base α L B P * total T W +
              error α L P * total T (fun t => spinResidual η (W t) (C t))) := by
  let m := i.scale 197
  let n := j.scale (3*base α L B P)
  let o := k.scale (error α L P)
  refine ⟨(f.add g).add ((m.add n).add o),?_⟩
  have h := (f.add g).total_add ((m.add n).add o)
  rw [f.total_add g,(m.add n).total_add o,m.total_add n,total_scale,total_scale,total_scale] at h
  exact h

end Absorption

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
