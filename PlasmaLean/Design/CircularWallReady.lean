/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSweepRadius

/-! # Nondegenerate normal charts with room for displacement -/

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

namespace CurvedFace
variable (i : CurvedFace)

theorem ready_chart {Ω : Set Space} (op : IsOpen Ω) (sub : range i.toTestFace.map ⊆ Ω) :
    ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, 0 < h → h < d →
      InjOn i.tube (openCell h) ∧
      (∀ p ∈ cutBox h, 0 < boxJac cartEquiv i.tube p) ∧
      MapsTo i.tube (cutBox h) Ω ∧
      Joins h Ω (fun p => i.toTestFace.map p.2) i.tube ∧
      ∀ Q : BoxPoint → Space, Angles Q →
        (∀ x ∈ cutBox h, ContDiffAt ℝ 1 Q x) →
        (∀ x ∈ cutBox h, dist (Q x) (i.tube x) ≤ d) →
        Joins h Ω (fun p => i.toTestFace.map p.2) Q := by
  obtain ⟨δ,pδ,near⟩ := i.nearby_chart op sub
  obtain ⟨a,pa,_,b⟩ := i.collar_bounds
  refine ⟨min δ a,lt_min pδ pa,?_⟩
  intro h ph hd
  obtain ⟨inj,join⟩ := near h ph (lt_min_iff.mp hd).1
  have j := join _ i.tube_angles (fun x _ => (i.tube_analytic i.normal_analytic x trivial).contDiffAt)
    (fun x _ => by simpa using pδ.le)
  refine ⟨inj,?_,?_,j,fun Q ang cq bd => join Q ang cq fun x hx =>
    (bd x hx).trans (min_le_left _ _)⟩
  · rintro ⟨r,q⟩ ⟨hr,hq⟩
    have rlt := hr.2.trans_lt (lt_min_iff.mp hd).2
    have v := (b r (by rwa [abs_of_nonneg hr.1]) q hq).1
    have p : 0 < i.area q := jac_positive i.toClockFace q
    exact lt_trans (by positivity : 0 < 1/2*i.area q) ((lt_div_iff₀ p).mp v)
  · intro x hx
    simpa [collapse] using j.mem 1 (right_mem_Icc.mpr zero_le_one) x hx

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
