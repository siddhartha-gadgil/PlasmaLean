/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPicardJoint

/-! # Analytic dependence on launch data at the right endpoint -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Picard
open Set Filter Topology

theorem endpoint {a b : ℝ} {V : ℝ → Plane → Plane} {X : Plane → ℝ → Plane}
    {z : Plane} (inside : (0:ℝ) ∈ Ioo a b)
    (family : ∀ᶠ y in 𝓝 z, X y 0 = y ∧ Tracks V (X y) a b) :
    AnalyticAt ℝ (fun y => X y b) z := by
  have ab := inside.1.trans inside.2
  have hb := right_mem_Icc.mpr ab.le
  have h := family.self_of_nhds.2 b hb
  have av : AnalyticAt ℝ (lift V) (b,X z b) := analyticAt_const.prod h.2
  obtain ⟨G,ag,paths⟩ := solution av
  let L := fun u => (b-u,u,X z u)
  have c : ContinuousAt L b := (continuousAt_const.sub continuousAt_id).prodMk_nhds
    (continuousAt_id.prodMk_nhds h.1.continuousAt)
  have tl : Tendsto L (𝓝[<] b) (𝓝 (0,b,X z b)) := by
    simpa [L] using c.continuousWithinAt (s := Iio b) |>.tendsto
  obtain ⟨u,hu,au,pu⟩ := ((show ∀ᶠ u in 𝓝[<] b, u ∈ Ioo a b from Ioo_mem_nhdsLT ab).and
    (tl.eventually (ag.eventually_analyticAt.and (eventually_eventually_nhds.mpr paths)))).exists
  let R := fun y => (b-u,u,X y u)
  have ar : AnalyticAt ℝ R z := analyticAt_const.prod (analyticAt_const.prod
    ((joint inside family u hu).comp (f := fun y => (u,y)) (x := z)
      (analyticAt_const.prod analyticAt_id)))
  apply (analyticAt_snd.comp (au.comp (f := R) ar)).congr
  filter_upwards [family,ar.continuousAt.eventually pu] with y hy path
  obtain ⟨g,zero,one,dg⟩ := path
  have res := track_match hy.2 (Ioo_subset_Icc_self hu) hb (g := g) zero dg
  exact congrArg Prod.snd (one.symm.trans res)

end PlasmaLean.Circular.Construction.Flow.Picard
