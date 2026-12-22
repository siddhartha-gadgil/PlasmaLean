/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPeriod

/-! # Initial defects and period data from the Hamiltonian at zero momentum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton.Setup
open Metric JetData

variable {q : Plan} {u : Setup q} {freq D A B J K Q : ℝ} {t : ℂ → ℂ} {Q₀ : Angular}

structure SeedBounds (u : Setup q) (freq D A B J K Q : ℝ) (t : ℂ → ℂ) (Q₀ : Angular) : Prop where
  state : ∀ z ∈ ball (0:ℂ) q.ρ, ∀ v ∈ strip q.s, (u.seed z).state v = (v.1,0,1,0,0)
  continuous : Continuous (fun p : ℝ × ℝ => Q₀ (p.1,p.2))
  average : mean Q₀ = (Q:ℂ)
  drift : ∀ z ∈ ball (0:ℂ) q.ρ, ‖t z‖ ≤ K*D
  energy : ∀ z ∈ ball (0:ℂ) q.ρ, ∀ v ∈ strip q.s, ‖u.H z v (v.1,0)‖ ≤ A*D^2
  velocity : ∀ z ∈ ball (0:ℂ) q.ρ, ∀ v ∈ strip q.s,
    ‖u.V z v (v.1,0)-(freq:ℂ)-t z‖ ≤ B*D^2
  twist : ∀ z ∈ ball (0:ℂ) q.ρ, ∀ v ∈ strip q.s,
    ‖fderiv ℂ (u.V z v) (v.1,0) (0,1)-Q₀ v‖ ≤ J*D

theorem identity_state {g : Labels} (x : g.X = Prod.fst) (w : g.W = 0) (v : Angles) :
    g.state v = (v.1,0,1,0,0) := by
  simp [Labels.state,readState,x,w,hasFDerivAt_fst.fderiv]

theorem Data.identity_values {w : Allowed q freq} (d : u.Data (w.atStep 0) u.seed)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) q.ρ) {v : Angles} (hv : v ∈ strip (w.atStep 0).s)
    (state : (u.seed z).state v = (v.1,0,1,0,0)) :
    (d.f z).E v = u.H z v (v.1,0) ∧
    (d.f z).T v = u.V z v (v.1,0) - (freq:ℂ) ∧
    (d.f z).Q v = fderiv ℂ (u.V z v) (v.1,0) (0,1) := by
  have h := (d.base z hz v hv).symm.trans state
  simp only [JetData.base,Prod.mk.injEq] at h
  obtain ⟨x,xu,j,wu,pj⟩ := h
  rw [j,mul_one] at pj
  obtain ⟨a,b,_,dv⟩ := d.values z hz v hv
  rw [x,pj] at a b dv
  have r := d.reg z hz
  rw [r.E v hv,r.T v hv,r.Q v hv,dv.fderiv]
  have f : (d.j z v).freq = (freq:ℂ) := r.freq v hv
  simp [JetData.E,JetData.R,pj,j,xu,wu,f,a,b,JetData.gradient]

namespace SeedBounds
variable (h : u.SeedBounds freq D A B J K Q t Q₀)
include h

theorem initial (he : A*D^2 ≤ q.e) (hv : B*D^2+K*D ≤ q.e) : u.Initial freq := by
  intro z hz v av
  have vel := (norm_add_le (u.V z v (v.1,0)-(freq:ℂ)-t z) (t z)).trans
    ((add_le_add (h.velocity z hz v av) (h.drift z hz)).trans hv)
  rw [sub_add_cancel] at vel
  simp only [defect,errorSize,h.state z hz v av,JetData.energy,winding,
    zero_mul,sub_zero,zero_add,mul_one,div_one,max_le_iff]
  exact ⟨(h.energy z hz v av).trans he,vel,vel⟩

theorem firstBounds (w : Allowed q freq) : u.FirstBounds w D A B J K Q t := by
  intro d z hz
  have valid := (d.reg z hz).valid
  have ps := (w.atStep 0).pos
  have inc (v : Angles) (hv : v ∈ strip (w.atStep 0).s) := smaller (q.width_le 0) hv
  have real (x y : ℝ) : ((x:ℂ),(y:ℂ)) ∈ strip (w.atStep 0).s := by simp [strip,ps]
  have eq (v : Angles) (hv : v ∈ strip (w.atStep 0).s) :=
    d.identity_values hz hv (h.state z hz v (inc v hv))
  refine ⟨h.drift z hz,?_,?_,?_⟩
  · intro v hv
    rw [(eq v hv).1]
    exact h.energy z hz v (inc v hv)
  · rw [← mean_const (t z)]
    apply mean_error (valid.T.trace ps) continuous_const
    intro x y
    rw [(eq _ (real x y)).2.1]
    exact h.velocity z hz _ (inc _ (real x y))
  · rw [← h.average]
    apply mean_error (valid.Q.trace ps) h.continuous
    intro x y
    rw [(eq _ (real x y)).2.2]
    exact h.twist z hz _ (inc _ (real x y))

end SeedBounds
end PlasmaLean.Circular.CoilControl.Newton.Setup
