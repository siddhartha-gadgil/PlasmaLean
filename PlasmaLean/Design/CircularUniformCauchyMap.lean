/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularUniformCauchyReal


/-! # Coordinate changes for uniformly bounded analytic data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Cauchy

open Fields Filter Topology Metric PlasmaLean.Circular.CoilControl.Newton

variable {ι : Type*} {x : Plane} {X : ι → Plane → Space}

theorem UniformData.precomp {g : Plane → Plane}
    (hf : UniformData X (g x)) (ag : AnalyticAt ℝ g x) :
    UniformData (fun i => X i ∘ g) x := by
  obtain ⟨F,r,M,pr,an,bd,eq⟩ := hf
  obtain ⟨A,da,ea⟩ := lift_scalar (analyticAt_fst.comp ag)
  obtain ⟨B,db,eb⟩ := lift_scalar (analyticAt_snd.comp ag)
  let G := fun z => (A z,B z)
  have dg : AnalyticAt ℂ G (embedPoint x) := da.prod db
  have eg : ∀ᶠ y in 𝓝 x, G (embedPoint y) = embedPoint (g y) :=
    (ea.and eb).mono fun _ h => Prod.ext h.1 h.2
  have tg : Tendsto G (𝓝 (embedPoint x)) (𝓝 (embedPoint (g x))) := by
    rw [← eg.self_of_nhds]
    exact dg.continuousAt
  obtain ⟨s,ps,sub⟩ := Metric.mem_nhds_iff.mp
    (dg.eventually_analyticAt.and (tg.eventually (ball_mem_nhds _ pr)))
  refine ⟨fun i => F i ∘ G,s,M,ps,fun i z hz =>
    (an i _ (sub hz).2).comp (sub hz).1,fun i z hz => bd i _ (sub hz).2,?_⟩
  filter_upwards [eg,ag.continuousAt.eventually eq] with y e h i
  simpa only [Function.comp_apply,e] using h i

theorem UniformData.rotate (hf : UniformData X x) (L : Space →L[ℝ] Space) :
    UniformData (fun i => L ∘ X i) x := by
  obtain ⟨F,r,M,pr,an,bd,eq⟩ := hf
  obtain ⟨G,_,act⟩ := lift_matrix (x := x) (B := fun _ => L) analyticAt_const
  let T := G (embedPoint x)
  refine ⟨fun i => T ∘ F i,r,‖T‖*M,pr,fun i z hz => (T.analyticAt _).comp (an i z hz),
    fun i z hz => (T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (bd i z hz) (norm_nonneg _)),?_⟩
  filter_upwards [eq] with y e i
  exact (act.self_of_nhds _).trans (congrArg L (e i))

end PlasmaLean.Circular.Construction.Flow.Cauchy
