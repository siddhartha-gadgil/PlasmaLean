/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPicardMatch
public import PlasmaLean.Design.CircularPicardPropagate
public import PlasmaLean.Design.CircularPicardSolution

/-! # Joint analytic dependence of planar trajectories on a common time interval -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Picard

variable {a b : ℝ} {V : ℝ → Plane → Plane} {X : Plane → ℝ → Plane}

theorem joint {z : Plane} (inside : (0:ℝ) ∈ Ioo a b)
    (family : ∀ᶠ y in 𝓝 z, X y 0 = y ∧ Tracks V (X y) a b) :
    ∀ t ∈ Ioo a b, AnalyticAt ℝ (fun p : ℝ × Plane => X p.2 p.1) (t,z) := by
  let U := {y | X y 0 = y ∧ Tracks V (X y) a b}
  have h := family.self_of_nhds.2
  have cont : ContinuousOn (X z) (Ioo a b) := fun t ht =>
    (h t (Ioo_subset_Icc_self ht)).1.continuousAt.continuousWithinAt
  refine propagate (U := U) family inside (family.mono fun _ hy => hy.1) cont ?_
  intro t ht
  have av : AnalyticAt ℝ (lift V) (t,X z t) :=
    analyticAt_const.prod (h _ (Ioo_subset_Icc_self ht)).2
  obtain ⟨G,ag,paths⟩ := solution av
  let L := fun q : (ℝ × ℝ) × Plane => (q.1.2-q.1.1,q.1.1,q.2)
  have al : AnalyticAt ℝ L ((t,t),X z t) :=
    ((analyticAt_snd.comp analyticAt_fst).sub (analyticAt_fst.comp analyticAt_fst)).prod
      ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd)
  have eq : L ((t,t),X z t) = (0,t,X z t) := by simp [L]
  refine ⟨fun q => (G (L q)).2,analyticAt_snd.comp (ag.comp_of_eq al eq),?_⟩
  have tl := al.continuousAt.tendsto
  rw [eq] at tl
  have both : ∀ᶠ q : (ℝ × ℝ) × Plane in 𝓝 ((t,t),X z t),
      q.1.1 ∈ Ioo a b ∧ q.1.2 ∈ Ioo a b :=
    continuousAt_fst.eventually ((continuousAt_fst.eventually (isOpen_Ioo.mem_nhds ht)).and
      (continuousAt_snd.eventually (isOpen_Ioo.mem_nhds ht)))
  filter_upwards [both,tl.eventually paths] with q hq path
  intro y hy start
  obtain ⟨g,zero,one,dg⟩ := path
  have res := track_match hy.2 (Ioo_subset_Icc_self hq.1) (Ioo_subset_Icc_self hq.2)
    (g := g) (by rw [zero,start]) dg
  exact congrArg Prod.snd (res.symm.trans one)

end Picard

end PlasmaLean.Circular.Construction.Flow
