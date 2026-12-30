/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Recovery

/-! # Collars of both reference interfaces inside a fixed buffer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i o : CurvedFace} {X Y A B : Map3} {K U V D W : Set Space}
    {l μ p q : ℝ} {f g : Label} {E : ℝ}

theorem collars (r : ReferenceStack i o l μ p q U V D) (u : WallBuffer o K W) :
    Collars i o (W \ core o.R o.z) := by
  have axis : circle 0 ∈ core i.R i.z := by
    obtain ⟨d,dp,go⟩ := r.oi
    exact mem_pathComponentIn_self
      (pathComponentIn_nonempty_iff.mp ⟨_,(go _ ⟨half_pos dp,half_lt_self dp⟩ 0).1⟩)
  have md := u.op.measurableSet.diff r.dom.oo.measurableSet
  have cd := u.cp.of_isClosed_subset isClosed_closure
    (closure_mono (show W \ core o.R o.z ⊆ W from sdiff_subset))
  have sd : W \ core o.R o.z ⊆ (core o.R o.z)ᶜ := fun _ h => h.2
  have sv : range o.toTestFace.map ⊆ W := by
    apply Subset.trans _ u.gap
    rw [o.closure_core_eq r.oo]
    exact subset_union_right
  have near : range o.toTestFace.map ⊆ closure (W \ core o.R o.z) :=
    fun _ h => subset_closure ⟨sv h,disjoint_left.mp o.core_off.symm h⟩
  have vac := o.loadStokes_vacuum r.oo (r.nest (subset_closure axis)) r.dom.co md cd sd
    u.op sv Subset.rfl
  obtain ⟨left,right⟩ := i.loadStokes_shell o r.oi r.oo axis r.dom.ci r.dom.co r.nest
  have sub (k : CurvedFace) (ok : k.Outward (core k.R k.z)) :
      range k.toTestFace.map ⊆ closure (core k.R k.z) := by
    rw [k.closure_core_eq ok]
    exact subset_union_right
  have sep := Disjoint.mono_left ((sub i r.oi).trans r.nest) o.core_off
  refine ⟨sep,i.loadStokes_core r.oi axis r.dom.ci,left,right,vac,sub i r.oi,?_,?_,near⟩
  · exact fun _ hx => subset_closure
      ⟨r.nest (sub i r.oi hx),disjoint_left.mp i.core_off.symm hx⟩
  · exact fun _ hx => closure_sdiff
      ⟨sub o r.oo hx,fun hn => disjoint_left.mp o.core_off (r.nest hn) hx⟩

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
