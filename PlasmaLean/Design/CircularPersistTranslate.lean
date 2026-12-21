/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistDeck

/-! # Invariance of local twist under deck transformations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract
open scoped RealInnerProductSpace

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}

theorem twists_translate (d : SectionWitness F R z ι) {P : Plane → Plane} {σ c : ℝ}
    {q : Plane} (h : Twists d P σ c q) (k : ℤ) :
    Twists d P σ c (q + k • ((2*π,0) : Plane)) := by
  let v := k • ((2*π,0) : Plane)
  have pc : Function.Periodic d.chart.C ((2*π,0) : Plane) := fun x => (chart_periodic d x).1
  have pr : Function.Periodic (fun z => d.chart.R z - z) ((2*π,0) : Plane) := by
    intro x
    simp only [(chart_periodic d x).2,add_sub_add_right_eq_sub]
  have r : d.chart.R (q + v) = d.chart.R q + v :=
    sub_left_inj.mp (by rw [add_sub_add_right_eq_sub]; exact pr.zsmul k q)
  obtain ⟨m,⟨n,eq,bd⟩,a,tw⟩ := h
  refine ⟨by simpa [strip] using m,?_,?_,?_⟩
  · rw [lifted_deck]
    refine ⟨by simpa [strip] using n,?_,?_⟩
    · rw [pc.zsmul k _,pc.zsmul k _,eq]
    · rw [r,dist_add_right]
      exact bd
  · have e : lifted d P = fun y => lifted d P (y-v) + v := by
      funext y
      simpa only [v,sub_add_cancel] using lifted_deck d P (y-v) k
    rw [e]
    have b : AnalyticAt ℝ (lifted d P) ((q+v)-v) := by rwa [add_sub_cancel_right]
    have sub : AnalyticAt ℝ (fun y => y-v) (q+v) := analyticAt_id.sub analyticAt_const
    exact (b.comp (f := fun y => y-v) sub).add analyticAt_const
  · have e : (fun t => (lifted d P ((q+v).1,t)).1) =
        (fun t => (lifted d P (q.1,t)).1 + v.1) := by
      funext t
      rw [show ((q+v).1,t) = (q.1,t) + k • ((2*π,0) : Plane) by ext <;> simp [v],
        lifted_deck]
      rfl
    rw [e,deriv_add_const,show (q+v).2 = q.2 by simp [v]]
    exact tw

end PlasmaLean.Circular.Construction.Flow.Persist
