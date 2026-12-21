/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLiftData

/-! # Stationarity of the balanced seed at zero pressure -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

open Metric JetData
namespace Setup.Data

theorem fixed {q : Plan} {u : Setup q} {p : Scale} {g : Lift}
    (d : u.Data p g) (width : p.s ≤ q.s) (atSeed : p.ω = u.a) (old : g 0 = u.seed 0) :
    d.update 0 = u.seed 0 := by
  have ht : (0:ℂ) ∈ ball (0:ℂ) q.ρ := mem_ball_self q.disc
  have h := d.reg 0 ht
  have eq (z : Angles) (hz : z ∈ strip p.s) :
      (d.f 0).E z = 0 ∧ (d.f 0).T z = 0 := by
    have zero := (u.balanced z (smaller width hz)).le
    obtain ⟨e,v,_⟩ := d.values 0 ht z hz
    rw [← old, d.base 0 ht z hz, ← atSeed, ← h.freq z hz, errorSize,
      energy_base _ (h.nz z hz) e, winding_base _ (h.nz z hz) v] at zero
    rw [h.E z hz, h.T z hz]
    exact ⟨norm_le_zero_iff.mp (max_le_iff.mp zero).1,
      norm_le_zero_iff.mp (max_le_iff.mp (max_le_iff.mp zero).2).2⟩
  obtain ⟨v,b,c,x⟩ := stationary (b := d.f 0) (ω := p.ω) p.pos
    (fun z hz => (eq z hz).1) (fun z hz => (eq z hz).2)
  unfold update Labels.advance updateX updateW
  simp [v, b, c, x, old]

end Setup.Data
end PlasmaLean.Circular.CoilControl.Newton
