/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTubeHolReal

/-! # Analytic identities for the moving Hamiltonian pencil -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric JetData Setup
open scoped Interval

namespace MetricSheet
variable {t m M β : ℝ} {S T : MetricSheet t m M β} {z w : Angles}
    {q : Plan} {x y D A B J Q : ℝ}



theorem Comparison.tube (d : S.Comparison T q x y D A B J Q)
    (ω : ℝ) (sp : S.Periodic) (tp : T.Periodic)
    (reg : ∀ z ∈ strip q.s, ∀ v : State5, dist v (z.1,0,1,0,0) < q.r → RegularAt S T z v)
    (bounds : ∀ t z v, d.pair.setup.tube t z v →
      ‖v.2.2.1‖ ≤ q.L ∧ ‖Setup.momentum v‖ ≤ q.L ∧ ‖d.pair.setup.twist t z v‖ ≤ q.M)
    (lower : ∀ t (x y : ℝ) v, d.pair.setup.tube t (x,y) v → q.m ≤ (d.pair.setup.twist t (x,y) v).re)
    (localBound : ∀ t z v, d.pair.setup.tube t z v →
      LocalBound (JetData.energy (d.pair.setup.H t z)) v q.r q.B ∧
      LocalBound (winding ω (d.pair.setup.V t z)) v q.r q.B) :
    d.pair.setup.Tube ω := by
  have inside {t z v} (a : d.pair.setup.tube t z v) :
      ∀ᶠ p : TubePoint in 𝓝 (t,z,v), RegularAt S T p.2.1 p.2.2 := by
    have le : dist v ((flatLift t).state z) ≤ q.r/2 := a.2.2
    rw [flat_state] at le
    have c : Continuous (fun p : TubePoint => dist p.2.2 (p.2.1.1,(0:ℂ),1,0,0)) := by fun_prop
    have cz : Continuous (fun p : TubePoint => p.2.1) := by fun_prop
    have b : dist v (z.1,0,1,0,0) < q.r := le.trans_lt (half_lt_self q.hr)
    filter_upwards [c.continuousAt.eventually (gt_mem_nhds b),
      cz.continuousAt.eventually ((strip_open q.s).eventually_mem a.2.1)] with p sm hs
    exact reg _ hs _ sm
  have ok {t z v} (a : d.pair.setup.tube t z v) : RegularAt S T z v := (inside a).self_of_nhds
  refine ⟨?_,?_,?_,d.ind,?_,bounds,lower,localBound⟩
  · exact ⟨fun _ _ _ a => (d.joint (inside a)).1,fun u p l v => (d.periods sp tp u p l v).1.1,
      fun u p l v => (d.periods sp tp u p l v).1.2,fun _ _ _ _ a hu hv => (d.real (ok a) hu hv).1⟩
  · exact ⟨fun _ _ _ a => (d.joint (inside a)).2.1,fun u p l v => (d.periods sp tp u p l v).2.1.1,
      fun u p l v => (d.periods sp tp u p l v).2.1.2,
      fun _ _ _ _ a hu hv => (d.real (ok a) hu hv).2.1⟩
  · exact ⟨fun _ _ _ a => (d.joint (inside a)).2.2,fun u p l v => (d.periods sp tp u p l v).2.2.1,
      fun u p l v => (d.periods sp tp u p l v).2.2.2,
      fun _ _ _ _ a hu hv => (d.real (ok a) hu hv).2.2⟩
  intro t z v a
  obtain ⟨_,s,k,h⟩ := ok a
  obtain ⟨i,j,l,_⟩ := d.deriv t s k h
  exact ⟨i,j,l⟩

end MetricSheet
end PlasmaLean.Circular.CoilControl.Newton
