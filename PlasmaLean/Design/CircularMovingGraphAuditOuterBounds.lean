/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditOuterHamiltonian

/-! # Small errors and full complex momentum control with one Lipschitz constant -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace OuterAudit

open MetricSheet

/-- The same coefficient data account for the zero section and the entire
complex momentum disk. -/
theorem bounds {μ N : ℝ} (pμ : 0 < μ) (pn : 1 ≤ N) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀, ∀ {t m M β s : ℝ}
      {S : ℝ → MetricSheet t m M β} {W : Set ℝ}, 0 ≤ t →
      (∀ x ∈ W, (S x).MarkedStrip x s) →
      (∀ x ∈ W, ∀ z ∈ strip s, (S x).SampleAt N μ z) →
      (∀ x ∈ W, ∀ y ∈ W, y < x → ∀ z ∈ strip s,
        ‖(S x).sample z 0 1 - (S y).sample z 0 1‖ ≤ (x-y)*N) →
      Strip S W s C := by
  obtain ⟨r,A,b⟩ := sample_bounds N pμ
  obtain ⟨B,pB,val,diff⟩ := Packet.bounds (Packet.compact N μ) (Packet.region_valid pμ)
  have pr := b.pr
  have pa := b.pc
  refine ⟨max (1/r) (max (A*N) (B*N)),by positivity,?_⟩
  intro C le t m M β s S W pt mark sm lp
  obtain ⟨cr,ca,cb⟩ := (show 1/r ≤ C ∧ A*N ≤ C ∧ B*N ≤ C by simpa [max_le_iff] using le)
  have pc := lt_of_lt_of_le (by positivity : 0 < 1/r) cr
  have rad : 1/C ≤ r := by rwa [div_le_iff₀ pc,mul_comm,← div_le_iff₀ pr]
  have mem (x) (hx : x ∈ W) (z) (hz : z ∈ strip s) :
      (S x).packet z ∈ Packet.region N μ := (sm x hx z hz).1.1.1
  have dist (x) (hx : x ∈ W) (y) (hy : y ∈ W) (z) (hz : z ∈ strip s) :
      ‖(S x).sample z 0 1 - (S y).sample z 0 1‖ ≤ |x-y| * N := by
    rcases lt_trichotomy y x with h|h|h
    · rw [abs_of_pos (sub_pos.mpr h)]
      exact lp x hx y hy h z hz
    · subst y
      simp
    rw [norm_sub_rev,abs_sub_comm,abs_of_pos (sub_pos.mpr h)]
    exact lp y hy x hx h z hz
  have factor {x u : ℝ} (cx : x*N ≤ C) (d : 0 ≤ u) :
      x * (u*N) ≤ C * u := by linarith [mul_le_mul_of_nonneg_right cx d]
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx z hz P hp
    obtain ⟨a,l,_⟩ := b.control (z := z) (w := (z.1,P)) (j := 1)
      (sm x hx z hz) (hp.le.trans rad) (by simpa using pr.le)
    exact ⟨holomorphic a,l.trans ((le_mul_of_one_le_right pa.le pn).trans ca)⟩
  · intro x hx y hy z hz P hp
    have e := b.compare (z := z) (w := (z.1,P)) (j := 1) (sm y hy z hz) (sm x hx z hz)
      (hp.le.trans rad) (by simpa using pr.le) (dist x hx y hy z hz)
    exact e.1.trans (factor ca (abs_nonneg _))
  · intro x hx z hz
    have bnd := (val _ (mem x hx z hz)).trans ((le_mul_of_one_le_right pB.le pn).trans cb)
    rw [packet_values,Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff] at bnd
    obtain ⟨a,v,_⟩ := (S x).coefficients ((mark x hx).straight z hz)
    unfold H V
    rw [a,v,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pt,mul_comm C]
    exact ⟨mul_le_mul_of_nonneg_left bnd.1 pt,mul_le_mul_of_nonneg_left bnd.2.1 pt⟩
  intro x hx y hy z hz
  have bnd := (diff _ (mem x hx z hz) _ (mem y hy z hz)).trans
    ((mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (dist x hx y hy z hz)) pB.le).trans
      (factor cb (abs_nonneg _)))
  simp only [packet_values,Prod.mk_sub_mk,Prod.norm_def,max_le_iff] at bnd
  obtain ⟨a,v,_⟩ := (S x).coefficients ((mark x hx).straight z hz)
  obtain ⟨c,u,_⟩ := (S y).coefficients ((mark y hy).straight z hz)
  unfold H V
  rw [a,v,c,u,← mul_sub,← mul_sub,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg pt,show C*t * |x-y| = t*(C * |x-y|) by ring]
  exact ⟨mul_le_mul_of_nonneg_left bnd.1 pt,mul_le_mul_of_nonneg_left bnd.2.1 pt⟩

end OuterAudit
end PlasmaLean.Circular.CoilControl.Newton
