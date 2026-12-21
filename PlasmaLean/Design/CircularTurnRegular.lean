/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWidthConstruction

/-! # Joint angular flow regularity on the open turn chart -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

/-- Extend to a larger angle window to obtain a single launch neighbourhood. -/
theorem turn_regular (g : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p) (n : ℕ) :
    ∀ᶠ z in 𝓝 (0:Plane), ∀ t ∈ Ioo (-(2*π)) (2*π), ContDiffAt ℝ n (fun y : ℝ × Plane => g.u y.2 y.1) (t,z) := by
  obtain ⟨G⟩ := flow_exists hh hp (T := 4*π) (by positivity)
  obtain ⟨r,K,hr,reg⟩ := velocity_tube hh hp (2*π)
  have incl : Icc (-(2*π)) (2*π) ⊆ Icc (-(4*π)) (4*π) :=
    Icc_subset_Icc (by linarith [pi_pos]) (by linarith [pi_pos])
  have agree : ∀ᶠ z in 𝓝 (0:Plane), EqOn (g.u z) (G.u z) (Icc (-(2*π)) (2*π)) := by
    filter_upwards [g.solution,G.solution,g.small hh hp r hr,G.small hh hp r hr] with z s b h j
    apply ODE_solution_unique_of_mem_Icc (v := speed p) (s := fun _ => Metric.closedBall 0 r)
      (K := K) (fun t ht => (reg t (Ioo_subset_Icc_self ht)).1)
      (show (0:ℝ) ∈ Ioo (-(2*π)) (2*π) from ⟨by linarith [pi_pos],two_pi_pos⟩)
      (fun t ht => (s.2 t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => (s.2 t (Ioo_subset_Icc_self ht)).1)
      (fun t ht => by simpa using (h t (Ioo_subset_Icc_self ht)).le)
      (fun t ht => (b.2 t (incl ht)).1.continuousAt.continuousWithinAt)
      (fun t ht => (b.2 t (incl (Ioo_subset_Icc_self ht))).1)
      (fun t ht => by simpa using (j t (incl (Ioo_subset_Icc_self ht))).le)
      (s.1.trans b.1.symm)
  let U := {x : ℝ × Plane | ContDiffAt ℝ n (fun y : ℝ × Plane => G.u y.2 y.1) x}
  have sub : Icc (-(2*π)) (2*π) ×ˢ {(0:Plane)} ⊆ interior U := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    change z = 0 at hz
    subst z
    have jt := G.joint_smooth_on hh hp (t := t)
      ⟨by linarith [ht.1,pi_pos],by linarith [ht.2,pi_pos]⟩ n
    exact mem_interior_iff_mem_nhds.mpr (jt.eventually (by simp))
  obtain ⟨u,v,_,hv,h1,h2,h3⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    isOpen_interior sub
  filter_upwards [hv.mem_nhds (h2 (mem_singleton _)),eventually_eventually_nhds.mpr agree]
    with z hz eq t ht
  have sm : ContDiffAt ℝ n (fun y : ℝ × Plane => G.u y.2 y.1) (t,z) :=
    interior_subset (h3 ⟨h1 (Ioo_subset_Icc_self ht),hz⟩)
  show ContDiffAt ℝ n (fun y : ℝ × Plane => g.u y.2 y.1) (t,z)
  apply sm.congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually eq,
      continuousAt_fst.eventually (isOpen_Ioo.mem_nhds ht)] with y hy hty
  exact hy (Ioo_subset_Icc_self hty)

end PlasmaLean.Circular.Construction.Flow
