/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorExtract

/-! # Radial separation of two launched interior sections -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist

variable {p : Poly}

/-- Strict radial separation protects both interiors, including their closures,
under any motion constrained to the chosen collars. -/
theorem interior_radial_pair (sm : SmallInterior p) (hh : IsHarmonic p)
    {a : ℝ} (ha : 0 < a) {V : Set Space} (sub : {x | infDist x mirrorAxis < a} ⊆ V)
    {d : ℝ} (pd : 0 < d) :
    ∃ (i o : InteriorSeed p) (e₀ e e₂ : ℝ), 0 < e₀ ∧ e₀ < e ∧ e < e₂ ∧ e₂ < 1 ∧
      {x | infDist x mirrorAxis ≤ e₂} ⊆ V ∧
      i.collar ⊆ {x | infDist x mirrorAxis ∈ Ioo e₀ e} ∧
      o.collar ⊆ {x | infDist x mirrorAxis ∈ Ioo e e₂} ∧
      i.collar ⊆ V ∧ o.collar ⊆ V ∧ Disjoint i.collar o.collar ∧
      i.collar ⊆ core o.R o.z ∧ closure (core i.R i.z) ⊆ core o.R o.z ∧
      core i.R i.z ⊂ core o.R o.z ∧ closure (core o.R o.z) ⊆ V ∧
      i.Launched d ∧ o.Launched d := by
  let r := min (a/2) (min d (1/2))
  have pr : 0 < r := by unfold r; positivity
  have ra : r < a := (min_le_left _ _).trans_lt (half_lt_self ha)
  have rd : r ≤ d := min_le_of_right_le (min_le_left _ _)
  have unit : r < 1 := (show r ≤ 1/2 from min_le_of_right_le (min_le_right _ _)).trans_lt
    (by norm_num)
  obtain ⟨o,e,pe,ib,oa,co⟩ := interior_seed sm hh pr
  obtain ⟨i,b,pb,_,ic,ci⟩ := interior_seed sm hh pe
  have be : b < e := (ci (i.contains (mem_range_self 0))).1.trans
    (ci (i.contains (mem_range_self 0))).2
  have er : e < r := (co (o.contains (mem_range_self 0))).1.trans
    (co (o.contains (mem_range_self 0))).2
  have inc : {x | infDist x mirrorAxis < r} ⊆ V :=
    fun _ hx => sub (lt_trans hx ra)
  have inO : i.collar ⊆ core o.R o.z := fun _ hx => ib (ci hx).2
  have s := ic.trans ib
  refine ⟨i,o,b,e,r,pb,be,er,unit,fun _ hx => sub (lt_of_le_of_lt hx ra),ci,co,
    inO.trans (subset_closure.trans (oa.trans inc)),fun _ hx => inc (co hx).2,
    disjoint_left.mpr (fun _ hi ho => (ci hi).2.not_ge (co ho).1.le),
    inO,s,⟨subset_closure.trans s,?_⟩,oa.trans inc,
    i.launched (fun _ hx => (ci hx).2.trans_le (er.le.trans rd)),
    o.launched (fun _ hx => (co hx).2.trans_le rd)⟩
  intro h
  have m : torusMap i.R i.z 0 ∈ range (torusMap i.R i.z) := mem_range_self 0
  exact pathComponentIn_subset (h (inO (i.contains m))) m

end Persist
end PlasmaLean.Circular.Construction.Flow
