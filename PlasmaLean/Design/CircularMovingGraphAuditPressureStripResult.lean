/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditPressureStripVaries
public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3Result

/-! # The pressure iteration and its parameter dependence on open strips alone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

namespace PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

/-- The local form of the pressure lemma. It uses the same solution at
every parameter and the same constants for both assertions. The phase
domain may be exactly the union of the input polydiscs. -/
theorem hjsolve_local {η ρ K s : ℝ} (d : η ∈ Ioc (0:ℝ) (1/2)) (p : 0 < ρ)
    (k : 1 ≤ K) (u : s ∈ Ioc (0:ℝ) 1) :
    ∃ eStar > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ {ω : ℝ}, |ω| ≤ K → ω ∈ retained η 3 →
      (∀ {D : Set Phase} {H : Hamiltonian} {g : Labels} {e : ℝ},
        LocalControlled D H g s ρ K → Errors H ω g s e → e ≤ eStar →
        let y := localSolution D H ω s g
        y.Smooth (s/2) ∧ (∀ z ∈ strip (s/2), atLift y z ∈ D) ∧
        Solves H ω y (s/2) ∧ Size (s/2) y g (C*e) ∧
        (RealOn H g s ρ → g.real → y.real) ∧
        (e = 0 → y.b = g.b ∧ y.c = g.c ∧ EqOn y.X g.X (strip s) ∧ EqOn y.W g.W (strip s))) ∧
      (∀ {U : Set ℂ} {D : ℂ → Set Phase} {H : ℂ → Hamiltonian} {g : Lift},
        IsOpen U → (∀ t ∈ U, LocalControlled (D t) (H t) (g t) s ρ K) →
        (∀ t ∈ U, Errors (H t) ω (g t) s eStar) →
        Varies H g U s ρ → Separate g U s →
        Joint (fun t => localSolution (D t) (H t) ω s (g t)) U (s/2)) := by
  refine ⟨_,threshold_pos η p k u.1,coefficient η ρ K s,le_max_left _ _,?_⟩
  intro ω w j
  refine ⟨fun c b h => hjsolve_open d p k u w j c b h,?_⟩
  intro U D H g op c b v m
  exact hjsolve_parameter d p k u w j op (fun t ht => (c t ht).extend u.1 p)
    (fun t ht => (c t ht).errors p (b t ht)) (v.extend op u.1 p k c m) m.extend

end PressureAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
