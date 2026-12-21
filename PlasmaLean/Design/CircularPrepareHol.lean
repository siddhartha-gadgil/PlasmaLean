/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPrepareJet
public import PlasmaLean.Design.CircularPrepareParam


/-! # Pressure dependence of the jet read from a lift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Real

open Metric Filter

namespace OnDisc

variable {g : Lift} {ρ s L : ℝ} (h : OnDisc g ρ s)
include h

theorem jac_pressure (z : Angles) (hz : z ∈ strip s) :
    DifferentiableOn ℂ (fun t => (g t).jac z) (ball 0 ρ) :=
  (h.values z hz).snd.snd.fst

theorem mom_pressure (nz : ∀ t ∈ ball (0:ℂ) ρ, ∀ z ∈ strip s, (g t).jac z ≠ 0)
    (z : Angles) (hz : z ∈ strip s) :
    DifferentiableOn ℂ (fun t => (g t).mom z) (ball 0 ρ) :=
  (h.values z hz).snd.snd.snd.snd.div (h.jac_pressure z hz) (fun t ht => nz t ht z hz)

theorem jetHol (hs : 0 < s) (hl : 0 ≤ L)
    (nz : ∀ t ∈ ball (0:ℂ) ρ, ∀ z ∈ strip s, (g t).jac z ≠ 0)
    (J : ∀ t ∈ ball (0:ℂ) ρ, StripFunction s L (g t).jac)
    (P : ∀ t ∈ ball (0:ℂ) ρ, StripFunction s L (g t).mom)
    (ω : ℝ) (H V : ℂ → Angles → Angles → ℂ) :
    JetHol ρ s (fun t => (g t).jet ω (H t) (V t)) := by
  have dj {z : Angles} (hz : z ∈ strip s) := strip_deriv_pressure hs hl J
    (fun x y => h.jac_pressure (x,y) (by simp [strip,hs])) hz
  have dp {z : Angles} (hz : z ∈ strip s) := strip_deriv_pressure hs hl P
    (fun x y => h.mom_pressure nz (x,y) (by simp [strip,hs])) hz
  exact ⟨h.jac_pressure,h.mom_pressure nz,fun _ hz => dj hz (1,0),fun _ hz => dj hz (0,1),
    fun _ hz => dp hz (1,0),fun _ hz => dp hz (0,1)⟩

end OnDisc

end PlasmaLean.Circular.CoilControl.Newton
