/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditPressureStripSize

/-! # No larger domain is needed than the union of the prescribed polydiscs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

namespace PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

variable {s t ρ K ω e : ℝ} {g h l : Labels} {H G : Hamiltonian} {z : Angles}

/-- The minimal required open phase domain. -/
def tube (g : Labels) (s ρ : ℝ) :=
  {v : Phase | ∃ z ∈ strip s, v ∈ ball (atLift g z) ρ}

theorem tube_open (g : Labels) (s ρ : ℝ) : IsOpen (tube g s ρ) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro v ⟨z,hz,hv⟩
  exact ⟨_,fun _ k => ⟨z,hz,k⟩,isOpen_ball,hv⟩

theorem tube_translation {u : Angles} {v : Phase}
    (deck : ∀ z, z + u ∈ strip s ↔ z ∈ strip s)
    (shift : ∀ z ∈ strip s, atLift g (z+u) = atLift g z + v) (w : Phase) :
    w + v ∈ tube g s ρ ↔ w ∈ tube g s ρ := by
  constructor
  · rintro ⟨z,hz,h⟩
    have h' : z-u ∈ strip s := (deck _).mp (by simpa)
    refine ⟨z-u,h',?_⟩
    have eq := shift _ h'
    rw [sub_add_cancel] at eq
    rwa [eq,mem_ball,dist_add_right] at h
  · rintro ⟨z,hz,h⟩
    refine ⟨z+u,(deck _).mpr hz,?_⟩
    rwa [shift z hz,mem_ball,dist_add_right]

/-- A strip lift, uniform first derivative and Jacobian bounds, holomorphy
on each prescribed polydisc, the lower bound on the real part of the mean,
and periodic values on the union suffice. -/
theorem controlled_on_tube (k : 1 ≤ K) (l : StripLift g s)
    (f : ∀ z ∈ strip s, Frame K (g.state z))
    (d : ∀ z ∈ strip s, Disc H (atLift g z) ρ K)
    (q : 1/K ≤ (mean (Q H g)).re)
    (x : ∀ u a p : ℂ, (u,a,p) ∈ tube g s ρ → H (u,a+2*π,p) = H (u,a,p))
    (u : ∀ b a p : ℂ, (b,a,p) ∈ tube g s ρ → H (b+2*π,a,p) = H (b,a,p)) :
    LocalControlled (tube g s ρ) H g s ρ K := by
  have F (z) (hz : z ∈ strip s) : Frame K ((extendLift s g).state z) := by
    rw [extend_state hz]
    exact f z hz
  have m : StripFunction s (K*K) (extendLift s g).mom :=
    l.extend.mom_strip (fun _ hz => (F _ hz).nz k) (fun _ hz => (F _ hz).momentum k)
  refine ⟨⟨tube_open _ _ _,?_,?_,x,u⟩,l,f,fun z hz _ hy => ⟨z,hz,hy⟩,d,q⟩
  · have dx (z : Angles) : z + ((2*π,0):Angles) ∈ strip s ↔ z ∈ strip s := by simp [strip]
    have shift (z) (hz : z ∈ strip s) :
        atLift g (z+((2*π,0):Angles)) = atLift g z + ((0,2*π,0):Phase) := by
      rw [← extend_atLift ((dx z).mpr hz),← extend_atLift hz]
      rcases z with ⟨a,b⟩
      simp [atLift,Labels.phase,l.extend.xa,m.pa]
    intro b a p
    simpa using (tube_translation (ρ := ρ) dx shift (b,a,p))
  have du (z : Angles) : z + ((0,2*π):Angles) ∈ strip s ↔ z ∈ strip s := by simp [strip]
  have shift (z) (hz : z ∈ strip s) :
      atLift g (z+((0,2*π):Angles)) = atLift g z + ((2*π,0,0):Phase) := by
    rw [← extend_atLift ((du z).mpr hz),← extend_atLift hz]
    rcases z with ⟨a,b⟩
    simp [atLift,Labels.phase,l.extend.xu,m.pu]
  intro b a p
  simpa using (tube_translation (ρ := ρ) du shift (b,a,p))

end PressureAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
