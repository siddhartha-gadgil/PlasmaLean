/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinKAMWindow

/-! # The finite pressure offset in the analytic outer branch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
namespace Anchor

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped RealInnerProductSpace Interval

variable {K B : Map3} {u t x y r s β m M : ℝ}

/-- The total jump trace is already an exact solution of the second jump
when both interfaces coincide, with all labels and periods unchanged. -/
def residual (a : WindingTrace K B u x r β) (b : WindingTrace K B t y s 0) :
    WindingTrace K a.X (t-u) y s 0 :=
  { b with jump := fun z => by rw [a.jump,b.jump]; ring }

/-- Absorb a real pressure into the speed coefficient, retaining the metric. -/
def absorb (g : MetricData) (t : ℝ) : MetricData :=
  { g with e := g.level t }

def complex (f : ComplexMetric) (t : ℝ) : ComplexMetric :=
  { f with e := f.level t }

theorem induced_absorb (a : WindingTrace K B u x r β) (b : WindingTrace K B t y s 0)
    (R : Plane → Plane) :
    absorb (induced (K ∘ R) (a.X ∘ R)) (t-u) = induced (K ∘ R) (b.X ∘ R) := by
  unfold absorb induced
  congr 1
  funext z
  simp only [MetricData.level,Function.comp_apply,real_inner_self_eq_norm_sq,a.jump,b.jump]
  ring

theorem branches (g : MetricData) (t : ℝ) :
    (absorb g t).H 0 = g.H t ∧ (absorb g t).V 0 = g.V t ∧
      (absorb g t).safe 0 = g.safe t := by
  refine ⟨?_,?_,?_⟩
  all_goals funext z
  · funext p
    simp [absorb,MetricData.H,MetricData.disc,MetricData.root,MetricData.level,MetricData.det]
  · funext p
    simp [absorb,MetricData.V,MetricData.disc,MetricData.root,MetricData.level,MetricData.det]
  ext w
  simp [absorb,MetricData.safe,MetricData.disc,MetricData.level,MetricData.det]

theorem analytic_branches (f : ComplexMetric) (t : ℝ) :
    (complex f t).H 0 = f.H t ∧ (complex f t).V 0 = f.V t ∧
      (complex f t).disc 0 = f.disc t := by
  refine ⟨?_,?_,?_⟩
  all_goals funext z w
  · simp [complex,ComplexMetric.H,ComplexMetric.disc,ComplexMetric.root,ComplexMetric.level,ComplexMetric.det]
  · simp [complex,ComplexMetric.V,ComplexMetric.disc,ComplexMetric.root,ComplexMetric.level,ComplexMetric.det]
  simp [complex,ComplexMetric.disc,ComplexMetric.level,ComplexMetric.det]

theorem regular {f : ComplexMetric} {z w : Newton.Angles} (h : f.Good t z w) :
    (complex f t).Good 0 z w := by
  refine ⟨h.a,h.b,h.c,h.e.add_const _,h.nz,?_⟩
  rw [(analytic_branches f t).2.2]
  exact h.slit

/-- A zero-pressure instance with exactly the original physical Hamiltonian
and exactly the same admissible real strip. -/
def rebased (S : MetricSheet t m M β) : MetricSheet 0 m M β where
  g := absorb S.g t
  f := complex S.f t
  ext := by
    intro z
    obtain ⟨a,b,c,e⟩ := S.ext z
    refine ⟨a,b,c,?_⟩
    simp [complex,absorb,ComplexMetric.level,MetricData.level,e]
  F := S.F
  c := S.c
  aff := S.aff
  P := S.P
  Q := S.Q
  lift := S.lift
  U := {
    S := S.U.S
    closed := S.U.closed
    energy := by rw [(branches S.g t).1]; exact S.U.energy
    velocity := by rw [(branches S.g t).2.1]; exact S.U.velocity
    segment := S.U.segment
    diff := by rw [(branches S.g t).1,(branches S.g t).2.1]; exact S.U.diff
    curv := by rw [(branches S.g t).2.1]; exact S.U.curv }
  r := S.r
  pos := S.pos
  safe := by rw [(branches S.g t).2.2]; exact S.safe

theorem identical (S : MetricSheet t m M β) :
    (rebased S).H = S.H ∧ (rebased S).V = S.V ∧
    (∀ R, (rebased S).g.ShiftMargin 0 R S.r S.F ↔ S.g.ShiftMargin t R S.r S.F) := by
  refine ⟨?_,?_,?_⟩
  · funext z w
    simp only [rebased,MetricSheet.H,ComplexMetric.relativeH,
      Complex.ofReal_zero,(analytic_branches S.f t).1]
  · funext z w
    simp only [rebased,MetricSheet.V,ComplexMetric.relativeV,
      Complex.ofReal_zero,(analytic_branches S.f t).2.1]
  intro R
  simp only [rebased,MetricData.ShiftMargin,(branches S.g t).2.2]


end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
