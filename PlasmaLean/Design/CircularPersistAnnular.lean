/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistBand
public import PlasmaLean.Design.CircularPersistPreserve

/-! # Area preserving twist maps on one periodic section band -/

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

def Annular (S : Set Plane) (σ c : ℝ) (V : Set Space) (b : ℝ) :=
  BranchTwist d S σ c V b ∧
  ∀ B : Space → Space, VacuumField V B →
    (∀ x ∈ V, ‖B x - target p x‖ ≤ b ∧ ‖fderiv ℝ B x - fderiv ℝ (target p) x‖ ≤ b) →
    Preserves S (lifted d (back B (2*π))) (area d B)

theorem on_band {b : ℝ} {U : Set Plane} (op : IsOpen U) (inc : U ⊆ copies S)
    (h : BranchTwist d S σ c V b) : Annular d U σ c V b := by
  have go : BranchTwist d U σ c V b := by
    intro B v bd
    refine ⟨lifted_degree d _,?_⟩
    intro y hy
    obtain ⟨q,hq,k,rfl⟩ := inc hy
    obtain ⟨tr,tw⟩ := (h B v bd).2 q hq
    have pc : Function.Periodic d.chart.C ((2*π,0) : Plane) := fun x => (chart_periodic d x).1
    rw [pc.zsmul k q]
    exact ⟨tr,twists_translate d tw k⟩
  exact ⟨go,fun B v bd => preserves d v op (go B v bd).2⟩

theorem seed_translate {q : Plane}
    (h : c < σ * deriv (fun t => (d.chart.R (q.1,t)).1) q.2) (k : ℤ) :
    let y := q + k • ((2*π,0) : Plane)
    c < σ * deriv (fun t => (d.chart.R (y.1,t)).1) y.2 := by
  let v := k • ((2*π,0) : Plane)
  have per : Function.Periodic (fun x => d.chart.R x - x) ((2*π,0) : Plane) := by
    intro x
    simp only [(chart_periodic d x).2,add_sub_add_right_eq_sub]
  have r (x) : d.chart.R (x+v) = d.chart.R x + v := by
    exact sub_left_inj.mp (by rw [add_sub_add_right_eq_sub]; exact per.zsmul k x)
  have e : (fun t => (d.chart.R ((q+v).1,t)).1) =
      (fun t => (d.chart.R (q.1,t)).1 + v.1) := by
    funext t
    rw [show ((q+v).1,t) = (q.1,t) + v by ext <;> simp [v],r]
    rfl
  dsimp only
  rw [e,deriv_add_const,show (q+v).2 = q.2 by simp [v] ]
  exact h

end Persist

end PlasmaLean.Circular.Construction.Flow
