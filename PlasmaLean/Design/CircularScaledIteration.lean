/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularScaledBudget
public import PlasmaLean.Design.CircularScaledWindow

/-! # Newton iteration with a prescribed linear displacement budget -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Metric JetData
namespace Setup
variable {q : Plan} (u : Setup q) {a δ ω : ℝ}

def rescale (pa : 0 < a) (ha : a ≤ 1) : Setup (q.scaleError a pa ha) :=
  ⟨u.a,u.H,u.V,u.seed,u.start,u.J,u.balanced⟩

variable {u} (h : LinearWindow q δ) (pa : 0 < a) (ha : a ≤ 1)

theorem Tube.rescale (tube : u.Tube ω) (pa : 0 < a) (ha : a ≤ 1) :
    (u.rescale pa ha).Tube ω := by
  have field {F} (b : u.AnalyticField F) : (u.rescale pa ha).AnalyticField F :=
    ⟨b.hol,b.xa,b.xu,b.real⟩
  exact ⟨field tube.H,field tube.V,field tube.Q,tube.ind,tube.diff,tube.bounds,tube.lower,
    tube.localBound⟩

def scaledSetup (u : Setup q) (h : LinearWindow q δ) (pa : 0 < a) (ha : a ≤ 1) :=
  (u.rescale pa ha).narrow (a*δ) (mul_pos pa h.1)
    ((h.le ha).trans (half_le_self q.disc.le))

theorem scaledAllowed (w : Allowed q ω) (h : LinearWindow q δ) (pa : 0 < a) (ha : a ≤ 1) :
    Allowed ((q.scaleError a pa ha).narrow (a*δ) (mul_pos pa h.1)) ω :=
  ⟨w.hw,(w.scaleError a pa ha).rate,(w.scaleError a pa ha).cost⟩

include h pa ha in
theorem scaled_iteration (w : Allowed q ω) (tube : u.Tube ω) (near : |ω-u.a| ≤ a*q.e/2) :
    ∃ G, (u.scaledSetup h pa ha).Sequence (scaledAllowed w h pa ha) G := by
  have init : (u.scaledSetup h pa ha).Initial ω := h.initial pa ha tube near
  have ok : (u.scaledSetup h pa ha).Tube ω :=
    (tube.rescale pa ha).narrow _ _ _
  obtain ⟨G,i,s,v⟩ := iterate init (ok.prepared (scaledAllowed w h pa ha))
  exact ⟨G,i,s,v⟩

end Setup

end PlasmaLean.Circular.CoilControl.Newton
