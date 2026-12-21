/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistScale

/-! # A simultaneous twist criterion for the normalized return maps -/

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

def BranchTwist (S : Set Plane) (σ c : ℝ) (V : Set Space) (b : ℝ) :=
  ∀ B : Space → Space, VacuumField V B →
    (∀ x ∈ V, ‖B x - target p x‖ ≤ b ∧ ‖fderiv ℝ B x - fderiv ℝ (target p) x‖ ≤ b) →
    (∀ x, lifted d (back B (2*π)) (x + ((2*π,0) : Plane)) =
      lifted d (back B (2*π)) x + ((2*π,0) : Plane)) ∧
    ∀ q ∈ S, Travels V B (2*π) (d.chart.C q) ∧ Twists d (back B (2*π)) σ c q

theorem apply_twist {U : Set Space} {S : Set Plane} {σ c a : ℝ}
    (tw : ∀ B : Space → Space, VacuumField V B →
      (∀ x ∈ V, dist (B x) (target p x) < a ∧
        dist (fderiv ℝ B x) (fderiv ℝ (target p) x) < a) →
      (∀ x, lifted d (back B (2*π)) (x + ((2*π,0) : Plane)) =
        lifted d (back B (2*π)) x + ((2*π,0) : Plane)) ∧
      ∀ q ∈ S, Travels V B (2*π) (d.chart.C q) ∧ Twists d (back B (2*π)) σ c q)
    (op : IsOpen V) (sub : V ⊆ U) {b : ℝ} (lt : b < a) :
    BranchTwist d S σ c U b := by
  intro B v bd
  have k := tw B (v.mono op sub) (fun x hx => by
    rw [dist_eq_norm,dist_eq_norm]
    exact ⟨(bd x (sub hx)).1.trans_lt lt,(bd x (sub hx)).2.trans_lt lt⟩)
  refine ⟨k.1,fun q hq => ⟨?_,(k.2 q hq).2⟩⟩
  obtain ⟨y,h,e,ok⟩ := (k.2 q hq).1
  exact ⟨y,h,e,fun t ht => ⟨(ok t ht).1,sub (ok t ht).2.1,(ok t ht).2.2⟩⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
