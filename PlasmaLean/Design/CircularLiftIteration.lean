/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLiftStep
public import PlasmaLean.Design.CircularLiftFixed

/-! # Iteration from local analytic data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Metric JetData
namespace Setup
variable {q : Plan} {u : Setup q} {g : Lift} {ω : ℝ} {n : ℕ}
  {w : Allowed q ω}

theorem Stage.advance (h : u.Stage ω n g) (d : u.Data (w.atStep n) g) :
    u.Stage ω (n+1) d.update := by
  constructor
  · rw [q.run.shrink]
    exact d.smooth h.smooth
  · intro t ht z hz
    have a : GoodAt q (n+1) t z := ⟨ht,hz⟩
    refine (dist_triangle _ ((g t).state z) _).trans ?_
    rw [q.spent_succ]
    linarith [(h.step d a).1,h.near t ht z a.before.2,q.cost_nn n]
  · intro t ht z hz
    exact (h.step d ⟨ht,hz⟩).2
  · intro eq
    exact d.fixed (q.width_le n) eq (h.fixed eq)

/-- The hypothesis concerns one input in a fixed neighborhood of the seed. -/
def Prepared (u : Setup q) (w : Allowed q ω) :=
  ∀ (n : ℕ) (g : Lift), OnDisc g q.ρ (q.run.width n) →
    (∀ t ∈ ball (0:ℂ) q.ρ, ∀ z ∈ strip (q.run.width n),
      dist ((g t).state z) ((u.seed t).state z) ≤ q.r/2) →
    (∀ t ∈ ball (0:ℂ) q.ρ, ∀ z ∈ strip (q.run.width n),
      u.defect ω g t z ≤ q.run.budget.e n) →
    Nonempty (u.Data (w.atStep n) g)

theorem iterate (init : u.Initial ω) (localData : u.Prepared w) :
    ∃ G : ℕ → Lift, G 0 = u.seed ∧ (∀ i, u.Stage ω i (G i)) ∧
      ∀ i, ∃ d : u.Data (w.atStep i) (G i), G (i+1) = d.update := by
  let F (i : ℕ) := {f : Lift // u.Stage ω i f}
  let D (i : ℕ) (f : F i) := Classical.choice (localData i f.val f.property.smooth
    (fun t ht z hz => (f.property.near t ht z hz).trans (q.spent_le i)) f.property.error)
  let G : ∀ i, F i := Nat.rec ⟨u.seed,u.initial init⟩ fun i f =>
    ⟨(D i f).update,f.property.advance (D i f)⟩
  exact ⟨fun i => (G i).val,rfl,fun i => (G i).property,fun i => ⟨D i (G i),rfl⟩⟩

end Setup

end PlasmaLean.Circular.CoilControl.Newton
