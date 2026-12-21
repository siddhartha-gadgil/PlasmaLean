/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPrepareRegular

/-! # Local preparation from fixed state-space estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Metric JetData
namespace Setup
variable {q : Plan} {u : Setup q} {ω : ℝ} {n : ℕ} {g : Lift}

namespace Window
variable (h : u.Window ω n g) {t : ℂ} {z : Angles}
include h

def prepare (w : Allowed q ω) : u.Data (w.atStep n) g where
  f := fun t => (g t).sources ω (u.H t) (u.V t)
  j := fun t => (g t).jet ω (u.H t) (u.V t)
  reg := fun _ ht => h.regular w ht
  family := ⟨fun _ ht => h.valid w ht,fun _ hz => h.pressure h.data.energy_field hz,
    fun _ hz => h.pressure h.data.divided_field hz,fun _ hz => h.pressure h.data.Q hz⟩
  hol := h.smooth.jetHol (w.atStep n).pos q.hL (fun _ ht _ hz => h.nz ht hz)
    (fun _ ht => h.jac ht) (fun _ ht => h.mom ht) ω u.H u.V
  base := fun t ht _ hz => (g t).base _ _ _ (h.nz ht hz)
  real := by
    intro t ht rt
    have sm := h.smooth.smooth t ht
    have re := h.smooth.real t ht rt
    exact ⟨h.traceField h.data.energy_field ht rt,h.traceField h.data.divided_field ht rt,
      h.traceField h.data.Q ht rt,sm.jac_real (w.atStep n).pos re,sm.mom_real (w.atStep n).pos re⟩
  values := by
    intro t ht z hz
    obtain ⟨dh,dv,eq⟩ := h.data.diff _ _ _ (h.mem ht hz)
    refine ⟨rfl,rfl,?_,?_⟩
    · have a := dh.hasFDerivAt
      rw [gradient_eq (fderiv ℂ (u.H t z) _),eq] at a
      exact a
    · have a := dv.hasFDerivAt
      rw [gradient_eq (fderiv ℂ (u.V t z) _)] at a
      exact a
  bounds := by
    intro t ht z hz
    have a := h.data.localBound _ _ _ (h.mem ht hz)
    rw [(g t).base ω (u.H t) (u.V t) (h.nz ht hz)] at a
    exact a

end Window

theorem Tube.prepared (d : u.Tube ω) (w : Allowed q ω) : u.Prepared w := by
  intro i f sm near err
  exact ⟨(show u.Window ω i f from ⟨d,sm,near,err⟩).prepare w⟩

end Setup

end PlasmaLean.Circular.CoilControl.Newton
