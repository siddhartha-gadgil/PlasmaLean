/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularReference

/-! # Uniform clock and position bounds between moving mirrors -/

public section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} {g : Flow p π} {θ : ℝ} (D : PhaseData g θ)

theorem phase_clock_upper :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ x in 𝓝 (2-cos θ,(0:Plane)), ∀ u ∈ Icc 0 (2*π),
      phaseClock (D.l x) (D.r x) (fun t => D.G (t,x)) (g.flightWeight x) u ≤ M := by
  let z := (2-cos θ,(0:Plane))
  let F := fun y : ℝ × ℝ × Plane => g.flightWeight y.2 y.1 / √(2*D.G y)
  have h := D.near.self_of_nhds
  have cf (t : ℝ) (ht : t ∈ Icc (D.l z) (D.r z)) : ContinuousAt F (t,z) := by
    have pos := h.2.2.2.2.2.2.1 t ht
    have hm : t ∈ Icc (-θ) θ := by simpa only [z,D.left,D.right] using ht
    exact (D.cw t hm 0).continuousAt.div
      ((continuousAt_const.mul (D.cg t hm 0).continuousAt).sqrt)
      (Real.sqrt_pos.mpr (mul_pos (by norm_num) pos)).ne'
  have c : ContinuousOn (fun t => F (t,z)) (Icc (D.l z) (D.r z)) :=
    fun t ht => ((cf t ht).comp (f := fun u => (u,z)) (by fun_prop)).continuousWithinAt
  obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn c).bddAbove
  have bound : ∀ᶠ x in 𝓝 z, ∀ t ∈ Icc (D.l x) (D.r x), F (t,x) < max 0 M + 1 := by
    apply moving_interval (P := fun y => F y < max 0 M + 1)
      (h.2.1.trans h.2.2.1) (D.cl 0).continuousAt (D.cr 0).continuousAt
    intro t ht
    have le : F (t,z) ≤ M := hM (mem_image_of_mem _ ht)
    exact (cf t ht).eventually (gt_mem_nhds (by linarith [le_max_right (0:ℝ) M]))
  refine ⟨max 0 M + 1,by positivity,?_⟩
  filter_upwards [D.near,bound] with x hx b u _
  exact (b _ (phase_mem (hx.2.1.trans hx.2.2.1) u)).le

theorem line_close (hh : IsHarmonic p) (hp : Seed.Fits p) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x in 𝓝 (2-cos θ,(0:Plane)), ∀ t ∈ Icc (D.l x) (D.r x),
      dist (linePosition g (t,x.2)) (circle t) < r := by
  have h := D.near.self_of_nhds
  apply moving_interval (P := fun y => dist (linePosition g (y.1,y.2.2)) (circle y.1) < r)
    (h.2.1.trans h.2.2.1) (D.cl 0).continuousAt (D.cr 0).continuousAt
  intro t ht
  have m : t ∈ Ioo (-π) π := ⟨h.1.trans_le ht.1,ht.2.trans_lt h.2.2.2.1⟩
  have cp : ContinuousAt (fun y : ℝ × ℝ × Plane => linePosition g (y.1,y.2.2))
      (t,2-cos θ,0) :=
    (linePosition_smooth g hh hp m 0).continuousAt.comp (x := (t,2-cos θ,(0:Plane)))
      (f := fun y : ℝ × ℝ × Plane => (y.1,y.2.2)) (by fun_prop)
  have cc : ContinuousAt (fun y : ℝ × ℝ × Plane => circle y.1) (t,2-cos θ,0) :=
    by unfold circle; fun_prop
  exact (cp.dist cc).eventually (gt_mem_nhds (by
    simpa [linePosition,position,g.zero t (Ioo_subset_Icc_self m)] using hr))

end PlasmaLean.Circular.Construction.Flow.PhaseData
