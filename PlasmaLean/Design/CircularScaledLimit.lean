/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularScaledLimitAnalytic

/-! # Quantitative complex convergence of corrected labels and their derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Real Topology Filter Metric

structure ScaledLimit (s total : ℝ) (C : Angles → ℝ) (f : ℕ → Angular) (seed g : Angular) : Prop where
  analytic : AnalyticOnNhd ℂ g (strip s)
  lim : ∀ z ∈ strip s, Tendsto (fun n => f n z) atTop (𝓝 (g z))
  dlim : ∀ z ∈ strip s, Tendsto (fun n => fderiv ℂ (f n) z) atTop (𝓝 (fderiv ℂ g z))
  bound : ∀ z ∈ strip s, dist (g z) (seed z) ≤ C z * total
  dbound : ∀ z ∈ strip s, dist (fderiv ℂ g z) (fderiv ℂ seed z) ≤ total

private theorem scaled {s : ℝ} {f : ℕ → Angular} {u : ℕ → ℝ} {C : Angles → ℝ}
    (hs : 0 < s) (su : Summable u) (hol : ∀ n, ∀ z ∈ strip s, DifferentiableAt ℂ (f n) z)
    (values : ∀ z ∈ strip s, ∀ n, dist (f n z) (f (n+1) z) ≤ C z*u n)
    (der : ∀ n, ∀ z ∈ strip s, dist (fderiv ℂ (f n) z) (fderiv ℂ (f (n+1)) z) ≤ u n)
    (pa : ∀ n x y, f n (x+2*π,y) - f n (x,y) = f n (2*π,0) - f n (0,0))
    (pu : ∀ n x y, f n (x,y+2*π) - f n (x,y) = f n (0,2*π) - f n (0,0)) :
    ∃ g, ScaledLimit s (∑' n, u n) C f (f 0) g := by
  obtain ⟨g,dg,tg⟩ := strip_limit su hol (fun z hz => ⟨C z,values z hz⟩) der
  obtain ⟨D,hd,bd⟩ := uniform_steps (f := fun n => fderiv ℂ (f n)) su der
  have eq (z) (hz : z ∈ strip s) : fderiv ℂ g z = D z :=
    (hasFDerivAt_of_tendstoUniformlyOn (strip_open s) hd
      (fun n w hw => (hol n w hw).hasFDerivAt) tg hz).fderiv
  refine ⟨g,?_,tg,fun z hz => ?_,fun z hz => ?_,fun z hz => ?_⟩
  · have zero := tg (0,0) (by simp [strip,hs])
    apply increments_analytic hs dg
    · intro x y h
      have shift := tg (x+2*π,y) (by simpa [strip] using h)
      have axis := tg (2*π,0) (by simp [strip,hs])
      exact tendsto_nhds_unique ((shift.sub (tg _ h)).congr'
        (Eventually.of_forall fun n => pa n x y)) (axis.sub zero)
    · intro x y h
      have shift := tg (x,y+2*π) (by simpa [strip] using h)
      have axis := tg (0,2*π) (by simp [strip,hs])
      exact tendsto_nhds_unique ((shift.sub (tg _ h)).congr'
        (Eventually.of_forall fun n => pu n x y)) (axis.sub zero)
  · rw [eq z hz]
    exact hd.tendsto_at hz
  · rw [dist_comm]
    simpa [tsum_mul_left] using dist_le_tsum_of_dist_le_of_tendsto
      (fun n => C z*u n) (values z hz) (su.mul_left _) (tg z hz) 0
  · rw [eq z hz,dist_comm]
    exact bd z hz

namespace Setup

theorem Sequence.scaled_limit {q : Plan} {u : Setup q} {ω : ℝ} {w : Allowed q ω}
    {G : ℕ → Lift} (h : u.Sequence w G) {t : ℂ} (ht : t ∈ ball (0:ℂ) q.ρ) :
    ∃ X W : Angular,
      ScaledLimit (q.s/2) (∑' n, q.run.budget.cost n) (fun _ => 1/2)
        (fun n => (G n t).X) (u.seed t).X X ∧
      ScaledLimit (q.s/2) (∑' n, q.run.budget.cost n)
        (fun z => q.L^2 + 1 + ‖z.1‖ + (1+|ω|)*‖z.2‖)
        (fun n => (G n t).W) (u.seed t).W W := by
  have hs : 0 < q.s/2 := by linarith [q.run.init,q.run.pos 0,q.run.room 0]
  have good (i : ℕ) {z : Angles} (hz : z ∈ strip (q.s/2)) : GoodAt q i t z :=
    ⟨ht,smaller (q.run.floor i) hz⟩
  have sm (i : ℕ) := (h.st i).smooth.smooth t ht
  have bd (i : ℕ) {z : Angles} (hz : z ∈ strip (q.s/2)) : dist ((G i t).state z)
      ((G (i+1) t).state z) ≤ q.run.budget.cost i / 2 := by
    obtain ⟨d,eq⟩ := h.up i
    rw [eq,dist_comm]
    exact ((h.st i).step d (good (i+1) hz)).1
  simp only [dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff] at bd
  rw [← h.init]
  simp only [exists_and_left,exists_and_right]
  constructor
  · refine scaled hs q.run.budget.summable (fun i z hz =>
      ((sm i).x z (good i hz).2).differentiableAt (by norm_num)) ?_ ?_ ?_ ?_
    · intro z hz i
      rw [dist_eq_norm,one_div,inv_mul_eq_div]
      exact (bd i hz).1
    · intro i z hz
      rw [dist_eq_norm]
      refine (complex_axes_bound (δ := q.run.budget.cost i / 2) ?_ ?_).trans_eq (by ring)
      · exact (bd i hz).2.2.1
      · exact (bd i hz).2.1
    · intro n x y
      have a := (sm n).xa 0 0
      simp only [zero_add] at a
      rw [(sm n).xa, a]
      ring
    · intro n x y
      have a := (sm n).xu 0 0
      simp only [zero_add] at a
      rw [(sm n).xu, a]
      simp
  · refine scaled hs q.run.budget.summable (fun i z hz =>
      ((sm i).w z (good i hz).2).differentiableAt (by norm_num)) ?_ ?_ ?_ ?_
    · intro z hz i
      obtain ⟨d,eq⟩ := h.up i
      simp only [eq]
      exact d.potential_dist (good (i+1) hz)
    · intro i z hz
      rw [dist_eq_norm]
      refine (complex_axes_bound (δ := q.run.budget.cost i / 2) ?_ ?_).trans_eq (by ring)
      · exact (bd i hz).2.2.2.2
      · exact (bd i hz).2.2.2.1
    · intro n x y
      have a := (sm n).wa 0 0
      simp only [zero_add] at a
      rw [(sm n).wa, a]
      ring
    · intro n x y
      have a := (sm n).wu 0 0
      simp only [zero_add] at a
      rw [(sm n).wu, a]
      ring

end Setup
end PlasmaLean.Circular.CoilControl.Newton
