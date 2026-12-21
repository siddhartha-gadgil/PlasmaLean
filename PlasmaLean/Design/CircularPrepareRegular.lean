/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPrepareSubstitute
public import PlasmaLean.Design.CircularPrepareMean
public import PlasmaLean.Design.CircularPrepareChain

/-! # Verification of the angular Newton hypotheses -/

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

theorem valid (w : Allowed q ω) (ht : t ∈ ball (0:ℂ) q.ρ) :
    ((g t).sources ω (u.H t) (u.V t)).Valid (w.atStep n) := by
  have bd (y) (hy : y ∈ strip (q.run.width n)) := h.err t ht y hy
  simp only [defect,errorSize,max_le_iff] at bd
  have twist := h.stripField h.data.Q ht
    (fun _ hy => (h.data.bounds _ _ _ (h.mem ht hy)).2.2)
  have ps : 0 < q.run.width n := (w.atStep n).pos
  exact ⟨h.stripField h.data.energy_field ht (fun _ hy => (bd _ hy).1),
    h.stripField h.data.divided_field ht (fun _ hy => (bd _ hy).2.2),twist,
    mean_coercive ps twist (fun x y => h.data.lower t x y _
      (h.mem ht (by simp [strip,ps])))⟩

theorem regular (w : Allowed q ω) (ht : t ∈ ball (0:ℂ) q.ρ) :
    Regular (w.atStep n) ((g t).sources ω (u.H t) (u.V t))
      ((g t).jet ω (u.H t) (u.V t)) q.L := by
  have err (y) (hy : y ∈ strip (q.run.width n)) := by
    obtain ⟨dh,dv,eq⟩ := h.data.diff _ _ _ (h.mem ht hy)
    exact (h.smooth.smooth t ht).errors hy ((h.jac ht).hol y hy) ((h.mom ht).hol y hy)
      ω (H := u.H t) (V := u.V t) (h.data.ind t y) dh dv eq
      (h.angular h.data.H ht hy) (h.angular h.data.V ht hy)
  have bd (y) (hy : y ∈ strip (q.run.width n)) := h.err t ht y hy
  simp only [defect,errorSize,max_le_iff] at bd
  refine ⟨⟨h.valid w ht,h.stripField h.data.winding_field ht (fun _ hy => (bd _ hy).2.1),
    fun _ _ => rfl,fun _ hy => h.nz ht hy,?_,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
    fun _ hy => (err _ hy).1,fun _ hy => (err _ hy).2⟩,q.hL,h.jac ht,h.mom ht,
    fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  intro y hy
  exact (h.smooth.smooth t ht).mixed hy ((h.jac ht).hol y hy) ((h.mom ht).hol y hy)
    (h.nz ht hy)

end Window
end Setup

end PlasmaLean.Circular.CoilControl.Newton
