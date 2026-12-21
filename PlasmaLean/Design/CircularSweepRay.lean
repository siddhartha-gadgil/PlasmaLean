/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSweepConstruction

/-! # Exterior rays above a torus section -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract
open scoped RealInnerProductSpace

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}

open PhaseData

theorem section_mem (h : IrrationalTorus p R z ι) {q : Plane} (pos : 0 < 1+q.1)
    (e : point (0,q) ∈ range (torusMap R z)) : ∃ t, q = slice R z (t,0) := by
  obtain ⟨⟨t,u⟩,eq⟩ := e
  have tor := h.2.1 1 one_pos
  have ce : cylPoint (1+q.1) 0 q.2 = cylPoint (R t u) u (z t u) :=
    (cyl_position 0 q).trans eq.symm
  obtain ⟨hr,hz,n,hn⟩ := (cylPoint_eq_iff_of_pos pos (tor.R_pos t u)).mp ce
  have per : Function.Periodic (fun y => slice R z (t,y)) (2*π) := by
    intro y
    simp [slice,tor.per_φ_R,tor.per_φ_z]
  have red : slice R z (t,u) = slice R z (t,0) := by
    rw [hn,mul_comm (2*π),← zsmul_eq_mul]
    exact per.zsmul n 0
  exact ⟨t,(show q = slice R z (t,u) from Prod.ext (show q.1 = R t u - 1 by linarith) hz).trans red⟩

theorem exterior_ray (h : IrrationalTorus p R z ι) {B : Space → Space} {a ε : ℝ}
    (c : ConfiningCore B R z a ε) {q : Plane} (pos : 0 < 1+q.1)
    (big : ∀ t, z t 0 < q.2) : point (0,q) ∉ core R z := by
  intro start
  let γ := fun y : ℝ => point (0,q.1,y)
  have cont : Continuous γ := point_smooth.continuous.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have off (y) (hy : y ∈ Ici q.2) : γ y ∉ range (torusMap R z) := by
    intro hit
    obtain ⟨u,e⟩ := section_mem h (q := (q.1,y)) pos hit
    have eq : y = z u 0 := congrArg Prod.snd e
    exact (big u).not_ge (eq ▸ (show q.2 ≤ y from hy))
  have inside (y) (hy : y ∈ Ici q.2) : γ y ∈ core R z := by
    have conn := (convex_Ici q.2).isPathConnected ⟨q.2,le_rfl⟩
    have join := conn.joinedIn q.2 le_rfl y hy
    exact JoinedIn.trans start ((join.map cont.continuousOn).mono
      (image_subset_iff.mpr fun u hu => off u hu))
  have co : Continuous (fun v : Space => v 2) :=
    (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).continuous
  obtain ⟨M,bd⟩ := (c.compact.image co).bddAbove
  let y := max q.2 M + 1
  have mem := inside y (show q.2 ≤ y from (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  have upper : γ y 2 ≤ M := bd (mem_image_of_mem _ (subset_closure mem))
  have eq : γ y 2 = y := by simp [γ,point,position,circle,coordVec]
  rw [eq] at upper
  exact (lt_add_one M).not_ge ((add_le_add_left (le_max_right q.2 M) _).trans upper)

end PlasmaLean.Circular.Construction.Flow.Persist
