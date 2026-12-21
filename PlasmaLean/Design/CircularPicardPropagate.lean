/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRigidConstruction

/-! # Propagation of real analytic flow dependence along an interval -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Picard
open Set Filter Topology

theorem propagate {X : Plane → ℝ → Plane} {z : Plane} {a b : ℝ} {U : Set Plane}
    (hu : U ∈ 𝓝 z) (inside : (0:ℝ) ∈ Ioo a b) (start : ∀ᶠ y in 𝓝 z, X y 0 = y)
    (cont : ContinuousOn (X z) (Ioo a b))
    (step : ∀ t ∈ Ioo a b, ∃ G : (ℝ × ℝ) × Plane → Plane,
      AnalyticAt ℝ G ((t,t),X z t) ∧
      ∀ᶠ q : (ℝ × ℝ) × Plane in 𝓝 ((t,t),X z t), ∀ y ∈ U,
        X y q.1.1 = q.2 → X y q.1.2 = G q) :
    ∀ t ∈ Ioo a b, AnalyticAt ℝ (fun p : ℝ × Plane => X p.2 p.1) (t,z) := by
  let F := fun p : ℝ × Plane => X p.2 p.1
  let S := {t : ℝ | AnalyticAt ℝ F (t,z)}
  have transfer (t : ℝ) (ht : t ∈ Ioo a b) :
      ∀ᶠ r in 𝓝 t, AnalyticAt ℝ (fun y => X y r) z → t ∈ S := by
    obtain ⟨G,ga,gs⟩ := step t ht
    have c : ContinuousAt (fun r => ((r,t),X z r)) t :=
      (continuousAt_id.prodMk_nhds continuousAt_const).prodMk_nhds
        (cont.continuousAt (isOpen_Ioo.mem_nhds ht))
    filter_upwards [c.eventually ga.eventually_analyticAt,
      c.eventually (eventually_eventually_nhds.mpr gs)] with r ar sr
    intro hr
    let L := fun p : ℝ × Plane => ((r,p.1),X p.2 r)
    have al : AnalyticAt ℝ L (t,z) :=
      (analyticAt_const.prod analyticAt_fst).prod (hr.comp (f := @Prod.snd ℝ Plane) (x := (t,z)) analyticAt_snd)
    apply (ar.comp (f := L) al).congr
    filter_upwards [al.continuousAt.eventually sr,continuousAt_snd.preimage_mem_nhds hu]
      with p hp up
    exact (hp p.2 up rfl).symm
  have op : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have c : ContinuousAt (fun r : ℝ => (r,z)) t := by fun_prop
    exact c.eventually (show AnalyticAt ℝ F (t,z) from ht).eventually_analyticAt
  have init : (0:ℝ) ∈ S :=
    (transfer 0 inside).self_of_nhds (analyticAt_id.congr (show id =ᶠ[𝓝 z] fun y => X y 0 from EventuallyEq.symm start))
  have cl : closure S ∩ Ioo a b ⊆ S := by
    rintro t ⟨ht,mem⟩
    obtain ⟨r,ar,sr⟩ := ((mem_closure_iff_frequently.mp ht).and_eventually
      (transfer t mem)).exists
    exact sr ((show AnalyticAt ℝ F (r,z) from ar).comp
      (f := fun y => (r,y)) (analyticAt_const.prod analyticAt_id))
  exact fun _ ht => isPreconnected_Ioo.subset_of_closure_inter_subset op ⟨0,inside,init⟩ cl ht

end PlasmaLean.Circular.Construction.Flow.Picard
