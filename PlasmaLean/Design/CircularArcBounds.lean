/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularIsolation

/-! # Two-sided control of the transverse displacement within one turn -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Real Set Harmonic Axis Filter Topology Metric

private theorem arc_gronwall {u du : ℝ → Plane} {K : NNReal} {t : ℝ}
    (ht : t ∈ Icc 0 (2*π)) (hd : ∀ s ∈ Icc 0 t, HasDerivAt u (du s) s)
    (hl : ∀ s ∈ Icc 0 t, ‖du s‖ ≤ K * ‖u s‖) :
    ‖u t‖ ≤ exp (K*(2*π)) * ‖u 0‖ := by
  have h := TubeFlow.pair_bound (u := u) (v := fun _ => (0:Plane))
    (du := du) (dv := fun _ => 0) (K := K) ht.1 hd (fun s _ => hasDerivAt_const s _)
    (fun s hs => by simpa using hl s hs)
  rw [sub_zero,sub_zero,mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg)) (norm_nonneg _))

/-- A uniform multiplicative bound on the distance to the axis at every
angle of a single turn. Reversing each partial arc gives the lower bound. -/
theorem arc_bounds {p : Poly} (g : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ z in 𝓝 (0:Plane), ∀ t ∈ Icc 0 (2*π),
      ‖g.u z t‖ ≤ M*‖z‖ ∧ ‖z‖ ≤ M*‖g.u z t‖ := by
  obtain ⟨r,K,hr,reg⟩ := velocity_tube hh hp (2*π)
  refine ⟨exp (K*(2*π)),exp_pos _,?_⟩
  filter_upwards [g.solution,g.small hh hp r hr] with z hs hm t ht
  let u := g.u z
  let du := fun s => speed p s (u s)
  have h0 : u 0 = z := hs.1
  have sub : Icc 0 t ⊆ Icc (-(2*π)) (2*π) :=
    Icc_subset_Icc (neg_nonpos.mpr (by positivity)) ht.2
  have hd (s : ℝ) (h : s ∈ Icc 0 t) : HasDerivAt u (du s) s := (hs.2 s (sub h)).1
  have hl (s : ℝ) (h : s ∈ Icc 0 t) : ‖du s‖ ≤ K * ‖u s‖ := by
    have inside : u s ∈ closedBall (0:Plane) r := by simpa using (hm s (sub h)).le
    have b := (reg s (sub h)).1.norm_sub_le inside (mem_closedBall_self hr.le)
    change ‖du s - speed p s 0‖ ≤ _ at b
    rw [show speed p s 0 = 0 from velocity_zero hp s,sub_zero,sub_zero] at b
    exact b
  have rev (s : ℝ) (h : s ∈ Icc 0 t) : t-s ∈ Icc 0 t :=
    ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  constructor
  · simpa only [h0] using arc_gronwall ht hd hl
  · have b := arc_gronwall (u := fun s => u (t-s)) (du := fun s => -du (t-s)) (K := K)
      ht (fun s h => by simpa [Function.comp_def] using
        (hd _ (rev s h)).scomp s ((hasDerivAt_id' s).const_sub t))
      (fun s h => by simpa using hl _ (rev s h))
    simpa only [sub_self,sub_zero,h0] using b

end PlasmaLean.Circular.Construction.Flow
