/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPhysicalControl


/-! # Restricting the middle vacuum to a prescribed open set -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PhaseData Stress

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space} {σ c τ β x : ℝ}
  {f : ℝ → ℝ} {r : ℝ} {H : ℝ ≃o ℝ} {d : SectionWitness F R z ι}

open CoilControl

open RotationSeries

open PlasmaLean.Circular.Construction.Flow.Cauchy





theorem MovingLaunch.restrict_outer {Z : ℝ → Plane} (go : MovingLaunch d V B x β Z)
    (control : ShellControl d V B Z (offset d x))
    (apart : Disjoint (range (sweptMap B Z (offset d x) d.k)) (closure (core R z)))
    {t m M : ℝ} (S : MetricSheet t m M β)
    (eq : S.g = induced (sweptMap B Z (offset d x) d.k) (B ∘ sweptMap B Z (offset d x) d.k))
    {O : Set Space} (inc : range (torusMap R z) ⊆ O)
    (near : closure (core (sweepR B Z (offset d x) d.k) (sweepZ B Z (offset d x) d.k)) \
      core R z ⊆ O)
    (out : range (sweptMap B Z (offset d x) d.k) ⊆ O) :
    OuterRealization S R z (V ∩ O) B x := by
  have tor := go.1.2.1
  rw [show (d.k:ℝ)-offset d x/(2*π) = x by
    rw [offset,mul_div_cancel_left₀ _ two_pi_pos.ne']; ring] at tor
  refine ⟨sweepR B Z (offset d x) d.k,sweepZ B Z (offset d x) d.k,
    go.1.2.2.2.2.1,go.2,control.1,apart,tor,eq,?_⟩
  intro U sub
  have a := control.2 U sub
  exact ⟨a.inner,a.outer,a.oi,a.oo,a.ci,a.co,a.nested,a.first,
    fun _ hz => ⟨a.middle hz,near hz⟩,
    fun _ hz => ⟨(a.inside hz).1,(a.inside hz).2,inc hz⟩,
    fun _ hz => ⟨⟨(a.outside hz).1,out hz⟩,(a.outside hz).2⟩⟩

end Persist
end PlasmaLean.Circular.Construction.Flow
