/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShellCompare
public import PlasmaLean.Design.CircularShellBox
public import PlasmaLean.Design.CircularShellOriginal
public import PlasmaLean.Design.CircularShellCenter

/-! # A compact time chart for the entire physical torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space} {σ c ω : ℝ} {S : Set Plane}
  {Y : ℝ → Plane} (d : SectionWitness F R z ι)

def sweptMap (B : Space → Space) (Z : ℝ → Plane) (ω : ℝ) (k : ℤ) :=
  let U := suspend (track B) Z (ω/(2*π))
  torusMap (fun x t => 1+(U (k*t-x) t).1) (fun x t => (U (k*t-x) t).2)

def travelChart (B : Space → Space) (q : ℝ × Plane) :=
  point (q.1,track B (d.chart.C q.2) q.1)

def box : Set Plane := Icc (-π) π ×ˢ Icc (-π) π

theorem box_time {q : Plane} (hq : q ∈ box) : q.2 ∈ Ioo (-(2*π)) (2*π) :=
  ⟨by linarith [pi_pos,hq.2.1],by linarith [pi_pos,hq.2.2]⟩

theorem swept_chart (sw : Sweep (track B) (d.chart.C ∘ Y) (ω/(2*π)) B)
    {q : Plane} (hq : q ∈ box) :
    sweptMap B (d.chart.C ∘ Y) ω d.k =ᶠ[𝓝 q] timeChart (travelChart d B) d.k ω Y := by
  filter_upwards [continuousAt_snd.eventually (isOpen_Ioo.eventually_mem (box_time hq))] with p hp
  unfold sweptMap torusMap timeChart travelChart
  dsimp only
  rw [sw.chart _ _ hp,cyl_position]
  have e : labelLin d.k ω p = d.k*p.2-p.1-p.2*(ω/(2*π)) := by
    simp [labelLin]
    ring
  rw [e]
  rfl

theorem travel_regular (sw : Sweep (track B) (d.chart.C ∘ Y) (ω/(2*π)) B)
    (ins : ∀ t, Y t ∈ strip d) (q : Plane) (hq : q ∈ box) :
    ContDiffAt ℝ 1 (travelChart d B) (q.2,Y (labelLin d.k ω q)) := by
  obtain ⟨_,_,_,_,chart⟩ := signed_chart d
  let t := labelLin d.k ω q
  let p := (q.2,Y t)
  have a : ContDiffAt ℝ 1 (fun w : ℝ × Plane => (d.chart.C w.2,w.1)) p :=
    ((chart _ (ins t)).1.contDiffAt.comp p contDiffAt_snd).prodMk contDiffAt_fst
  have b : ContDiffAt ℝ 1 (fun y : Plane × ℝ => track B y.1 y.2) (d.chart.C (Y t),q.2) :=
    (sw.smooth t _ (box_time hq)).contDiffAt
  exact point_smooth.contDiffAt.comp p (contDiffAt_fst.prodMk (b.comp p a (g := fun y : Plane × ℝ => track B y.1 y.2)))

end Persist

end PlasmaLean.Circular.Construction.Flow
