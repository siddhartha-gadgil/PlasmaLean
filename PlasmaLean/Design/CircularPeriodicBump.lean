/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPeriodicEikonal

/-! # Periodizing a strict local improvement of a dominated primitive -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology


open Fields Forms Contract
open scoped RealInnerProductSpace

variable {A : (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] Space)} {F : ℝ × ℝ → ℝ} {m : ℝ}

private def bumpOffset (n k : ℤ) : ℝ × ℝ := (n • (2*π),k • (2*π))

private theorem bumpOffset_zero {n k : ℤ} (h : ‖bumpOffset n k‖ < 2*π) : bumpOffset n k = 0 := by
  have aux (j : ℤ) (hj : ‖j • (2*π)‖ < 2*π) : j = 0 := by
    by_contra a
    have one : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs a
    rw [zsmul_eq_mul,Real.norm_eq_abs,abs_mul,abs_of_pos two_pi_pos] at hj
    exact (not_le.mpr hj) (le_mul_of_one_le_left two_pi_pos.le one)
  rw [aux n ((norm_fst_le (bumpOffset n k)).trans_lt h),aux k ((norm_snd_le (bumpOffset n k)).trans_lt h)]
  simp [bumpOffset]

private theorem bumpOffset_shift {E : Type*} {P : ℝ × ℝ → E}
    (px : ∀ x t, P (x+2*π,t) = P (x,t)) (pt : ∀ x t, P (x,t+2*π) = P (x,t))
    (n k : ℤ) (q : ℝ × ℝ) : P (q+bumpOffset n k) = P q := by
  have ex : Function.Periodic (fun x => P (x,q.2+k • (2*π))) (2*π) := fun _ => px _ _
  have et : Function.Periodic (fun t => P (q.1,t)) (2*π) := pt _
  exact (ex.zsmul n q.1).trans (et.zsmul k q.2)

open scoped Classical in
theorem periodic_bump (ca : Continuous A)
    (px : ∀ x t, A (x+2*π,t) = A (x,t)) (pt : ∀ x t, A (x,t+2*π) = A (x,t))
    (h : Dominated A F)
    (fx : ∀ x t, F (x+2*π,t) = F (x,t)) (ft : ∀ x t, F (x,t+2*π) = F (x,t)+m)
    {q : ℝ × ℝ} {r : ℝ} (rp : 0 < r) (lt : r < π) {G : ℝ × ℝ → ℝ}
    (up : F q < G q) (cg : Continuous G) (edge : ∀ x ∈ Metric.sphere q r, G x ≤ F x)
    (localG : ∀ x ∈ Metric.closedBall q r, ∀ y ∈ Metric.closedBall q r,
      ∀ z ∈ Metric.closedBall q r, G y - G x ≤ ‖A z (y-x)‖) :
    ∃ H, Dominated A H ∧ (∀ x t, H (x+2*π,t) = H (x,t)) ∧
      (∀ x t, H (x,t+2*π) = H (x,t)+m) ∧ H =ᶠ[𝓝 q] G := by
  let J := fun x => if x ∈ Metric.closedBall q r then max (F x) (G x) else F x
  have hj : Dominated A J := h.bump rp edge localG
  let D := fun x => J x - F x
  let V := fun y => {a : ℝ | ∃ n k : ℤ, D (y+bumpOffset n k) = a}
  have orig (x) : D x ∈ V x := ⟨0,0,by simp [bumpOffset,Prod.add_def]⟩
  have ne (x) : (V x).Nonempty := ⟨_,orig x⟩
  have cf := (h.local_lipschitz ca).continuous
  obtain ⟨M,b⟩ := (isCompact_closedBall q r).exists_bound_of_continuousOn
    (cg.sub cf).continuousOn
  have ub (x) : BddAbove (V x) := by
    refine ⟨|M|,?_⟩
    rintro _ ⟨n,k,rfl⟩
    generalize x + bumpOffset n k = z
    unfold D J
    split
    · rename_i hz
      rw [← max_sub_sub_right,sub_self]
      exact max_le (abs_nonneg _) ((le_abs_self _).trans ((b z hz).trans (le_abs_self M)))
    simp
  have per (x) (n k : ℤ) : V (x+bumpOffset n k) = V x := by
    ext a
    constructor
    · rintro ⟨i,j,rfl⟩
      refine ⟨n+i,k+j,?_⟩
      simp only [bumpOffset,add_smul,add_assoc,Prod.mk_add_mk]
    rintro ⟨i,j,rfl⟩
    refine ⟨i-n,j-k,?_⟩
    simp only [bumpOffset,sub_smul,add_assoc,Prod.mk_add_mk,add_sub_cancel]
  refine ⟨fun x => F x + sSup (V x),?_,?_,?_,?_⟩
  · intro x y c bc
    dsimp only
    suffices e : sSup (V y) ≤ c + F x + sSup (V x) - F y by linarith
    apply csSup_le (ne y)
    rintro _ ⟨n,k,rfl⟩
    have l := le_csSup (ub x) (show D (x+bumpOffset n k) ∈ V x from ⟨n,k,rfl⟩)
    have d := hj.translate (bumpOffset n k) 0 (bumpOffset_shift px pt n k) x y c bc
    have e := bumpOffset_shift (P := fun z => F (y+z) - F (x+z))
      (by intro u t; simp only [Prod.add_def,← add_assoc,fx])
      (by intro u t; simp only [Prod.add_def,← add_assoc,ft,add_sub_add_right_eq_sub]) n k 0
    simp only [zero_add,add_zero] at e
    unfold D at *
    linarith
  · intro x t
    have e := per (x,t) 1 0
    simp [bumpOffset] at e
    simp only [fx,e]
  · intro x t
    have e := per (x,t) 0 1
    simp [bumpOffset] at e
    simp only [ft,e]
    ring
  filter_upwards [Metric.ball_mem_nhds q rp,cf.continuousAt.eventually_lt cg.continuousAt up]
    with x hx hi
  have xc := Metric.ball_subset_closedBall hx
  have eq : D x = G x - F x := by simp only [D,J,ite_eq_left xc,max_eq_right hi.le]
  have top : sSup (V x) = D x := by
    refine le_antisymm (csSup_le (ne x) ?_) (le_csSup (ub x) (orig x))
    rintro _ ⟨n,k,rfl⟩
    by_cases inside : x+bumpOffset n k ∈ Metric.closedBall q r
    · have d := dist_triangle (x+bumpOffset n k) q x
      rw [dist_eq_norm,add_sub_cancel_left,dist_comm q x] at d
      have e := bumpOffset_zero (n := n) (k := k) (by
        linarith [Metric.mem_closedBall.mp inside,Metric.mem_ball.mp hx])
      simp [e]
    rw [eq]
    simp only [D,J,ite_eq_right inside,sub_self]
    exact sub_nonneg.mpr hi.le
  rw [top,eq]
  ring

end PlasmaLean.Circular.Construction.Flow
