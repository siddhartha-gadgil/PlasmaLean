/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSweepPath

/-! # Agreement of consecutive paths across the seam -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real Vacuum Axis


theorem track_seam {V : Set Space} {B : Space → Space} {x y : Plane}
    (vac : VacuumField V B) (tx : Travels V B (2*π) x) (ty : Travels V B (2*π) y)
    (ey : back B (2*π) x = y) (t : ℝ) (ht : t ∈ Ioo (-(2*π)) 0) :
    track B y t = track B x (t+2*π) := by
  let f := fun s => track B x (s+2*π)
  have h := track_path vac ty
  have sub : Icc t 0 ⊆ Icc (-(2*π)) (2*π) := Icc_subset_Icc ht.1.le two_pi_pos.le
  apply (path_compare (B := B) (y := f) ht.2.le (fun s hs => h.2 s (sub hs)) ?_).mpr
  · simpa [f,h.1] using ey.symm.trans ((track_path vac tx).back_eq two_pi_pos.le)
  intro s hs
  have m : s + 2*π ∈ Icc (-(2*π)) (2*π) := by
    constructor <;> linarith [ht.1,hs.1,hs.2,two_pi_pos]
  obtain ⟨d,v,p⟩ := track_solution vac tx _ m
  have dv : HasDerivAt f (speedOf B s (f s)) s := by
    have e : speedOf B (s+2*π) (f s) = speedOf B s (f s) := by
      simp [speedOf,position,circle,angular,radial]
    rw [← e]
    simpa only [one_smul,Function.comp_def] using
      d.scomp s ((hasDerivAt_id' s).add_const (2*π))
  have mem : point (s,f s) ∈ V := by simpa [point,position,circle,f] using v
  have pos : 0 < angular s (B (point (s,f s))) := by
    simpa [point,position,circle,angular,f] using p
  exact ⟨dv,speed_smooth ((vac.contDiffOn.contDiffAt
    (vac.isOpen.mem_nhds mem)).of_le (by norm_num)) pos⟩

end PlasmaLean.Circular.Construction.Flow.Persist
