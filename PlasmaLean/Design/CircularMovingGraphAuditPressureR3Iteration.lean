/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3Recurrence

/-! # A deterministic sequence of analytic lifts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

/-- The actual sequence does not depend on any auxiliary radii, budgets or
uniform bounds, only on the Hamiltonian, frequency and starting labels. -/
def path (H : Hamiltonian) (ω : ℝ) (g : Labels) : ℕ → Labels
  | 0 => g
  | n+1 => correct H ω (path H ω g n)

structure Start (d : Course) (H : Hamiltonian) (g : Labels) : Prop where
  control : Controlled H g d.s d.ρ d.K
  errors : Errors H d.ω g d.s d.e

structure Stage (d : Course) (H : Hamiltonian) (g : Labels) (n : ℕ) : Prop where
  smooth : (path H d.ω g n).Smooth (width d.s n)
  change : Change (width d.s n) (path H d.ω g n) g (d.spent n)
  errors : Errors H d.ω (path H d.ω g n) (width d.s n) (errors d.e n)

variable {d : Course} {H : Hamiltonian} {g : Labels} {n : ℕ}

theorem Stage.near (h : Stage d H g n) {z : Angles} (hz : z ∈ strip (width d.s n)) :
    dist ((path H d.ω g n).state z) (g.state z) ≤ margin d.ρ d.K :=
  (h.change.state _ hz).trans ((d.total n).trans d.safe)

theorem Stage.control (h : Stage d H g n) (a : Start d H g) :
    Controlled H (path H d.ω g n) (width d.s n) (d.ρ/2) (2*d.K) :=
  a.control.neighbour d.positive d.one ((half_pos d.stripSize.1).trans_le (d.floor n))
    (d.left n) h.smooth (fun _ hz => h.near hz)

theorem Stage.advance (h : Stage d H g n) (a : Start d H g) :
    Change (width d.s (n+1)) (path H d.ω g (n+1)) (path H d.ω g n) (d.cost n) ∧
      Stage d H g (n+1) := by
  have c := h.control a
  obtain ⟨x,y⟩ := (d.test n).step c h.errors (d.allowed n)
  have X : Change (width d.s (n+1)) (path H d.ω g (n+1)) (path H d.ω g n) (d.cost n) := by
    rw [narrower,path]
    exact x.mono le_rfl (d.cost_bound n)
  refine ⟨X,?_,?_,?_⟩
  · rw [narrower,path]
    exact (d.test n).smooth c h.errors
  · rw [Course.spent,Finset.sum_range_succ,add_comm _ (d.cost n)]
    exact X.add (h.change.mono (d.narrower' n) le_rfl)
  · rw [narrower,path]
    exact y.mono (d.error_bound n)

namespace Start
variable (a : Start d H g)
include a

theorem stage (n : ℕ) : Stage d H g n := by
  induction n with
  | zero =>
    have h : Change d.s g g 0 :=
      ⟨by simp,by simp,fun _ _ => by simp,fun _ _ => by simp⟩
    constructor
    · simpa [path,width,stride] using a.control.smooth
    · simpa [path,width,stride,Course.spent] using h
    · simpa [path,width,stride,PressureAudit.errors] using a.errors
  | succ n ih => exact (ih.advance a).2

theorem increment (n : ℕ) :
    Change (d.s/2) (path H d.ω g (n+1)) (path H d.ω g n) (d.cost n) :=
  ((a.stage n).advance a).1.mono (d.floor (n+1)) le_rfl

theorem real (r : RealOn H g d.s d.ρ) (m : g.real) (n : ℕ) :
    (path H d.ω g n).real := by
  induction n with
  | zero => exact m
  | succ n ih =>
    have h := a.stage n
    have v := a.control.real_neighbour d.positive d.one r (d.left n)
      (h := path H d.ω g n) (fun _ hz => h.near hz)
    exact (d.test n).real (h.control a) h.errors v ih

end Start

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
