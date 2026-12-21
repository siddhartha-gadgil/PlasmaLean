/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistConserve

/-! # The invariant area law in angular and action coordinates -/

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
  {V : Set Space} (d : SectionWitness F R z ι)


variable {B : Space → Space} {S : Set Plane} {σ c : ℝ}

def RegularArea (ρ : Plane → ℝ) (x : Plane) := AnalyticAt ℝ ρ x ∧ 0 < ρ x

theorem area_law (vac : VacuumField V B) (op : IsOpen S)
    (ok : ∀ q ∈ S, Travels V B (2*π) (d.chart.C q) ∧ Twists d (back B (2*π)) σ c q)
    (x : Plane) (hx : x ∈ S) :
    let T := lifted d (back B (2*π))
    RegularArea (area d B) x ∧ RegularArea (area d B) (T x) ∧
      area d B (T x) * (fderiv ℝ T x).det = area d B x ∧ 0 < (fderiv ℝ T x).det := by
  let P := back B (2*π)
  let T := lifted d P
  obtain ⟨tr,ins,b,atx,_⟩ := ok x hx
  obtain ⟨⟨mx,px⟩,⟨my,py⟩⟩ := ends tr
  have ex : d.chart.C (T x) = back B (2*π) (d.chart.C x) := b.2.1
  rw [← ex] at my py
  have rx := area_regular d vac ins mx px
  have ry := area_regular d vac b.1 my py
  obtain ⟨_,_,_,_,chart⟩ := signed_chart d
  obtain ⟨ap,mag⟩ := weighted_return vac tr
  have eq : P ∘ d.chart.C =ᶠ[𝓝 x] d.chart.C ∘ T := by
    filter_upwards [op.mem_nhds hx] with u hu using (ok u hu).2.2.1.2.1.symm
  have law := det_pullback eq ap.differentiableAt (chart _ ins).1.differentiableAt
    atx.differentiableAt (chart _ b.1).1.differentiableAt
  have inv : area d B (T x) * (fderiv ℝ T x).det = area d B x := by
    unfold area
    rw [mul_assoc,mul_assoc,← law,ex,← mul_assoc (fluxWeight B _),mag]
  refine ⟨rx,ry,inv,?_⟩
  exact pos_of_mul_pos_right (inv.symm ▸ rx.2 : 0 < area d B (T x) * (fderiv ℝ T x).det) ry.2.le

end Persist

end PlasmaLean.Circular.Construction.Flow
