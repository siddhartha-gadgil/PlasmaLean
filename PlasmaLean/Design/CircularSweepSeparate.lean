/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSweepTorus
public import PlasmaLean.Design.CircularSweepApart

/-! # Separation after projection to the physical section -/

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

theorem separate_launch {f : ℝ → ℝ} {r : ℝ} (pf : Function.Periodic f (2*π))
    (eq : range (fun x => d.chart.C (x,f x)) = range d.Z)
    (pr : 0 < r) (sub : band f r ⊆ strip d)
    (ins : ∀ t, Y t ∈ band f r) (off : ∀ t, (Y t).2 ≠ f (Y t).1) :
    Disjoint (range (d.chart.C ∘ Y)) (range d.Z) := by
  rw [← eq,Set.disjoint_left]
  rintro _ ⟨t,rfl⟩ ⟨u,e⟩
  obtain ⟨k,hk⟩ := chart_deck d (sub (ins t))
    (sub (show (u,f u) ∈ band f r by simpa [band] using pr)) e.symm
  apply off t
  rw [hk]
  simpa using (pf.zsmul k u).symm

def sweepRange (B : Space → Space) (Z : ℝ → Plane) (ω : ℝ) (k : ℤ) :=
  let U := suspend (track B) Z (ω/(2*π))
  range (torusMap (fun x t => 1+(U (k*t-x) t).1) (fun x t => (U (k*t-x) t).2))

end Persist

end PlasmaLean.Circular.Construction.Flow
