/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFullTube
public import PlasmaLean.Design.CircularMovingNarrow

/-! # Uniform off-graph sample bounds for periodic sheets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton


open MetricSheet

theorem PeriodicData.sample_family {W : Set ℝ} {t m M β s δ B : ℝ}
    (S : ℝ → MetricSheet t m M β)
    (h : PeriodicData W (fun y => (S y).g) (fun y => (S y).F) s)
    (ps : 0 < s) (pd : 0 < δ) (pb : 0 < B) (ht : t ∈ Icc (0:ℝ) 1)
    (bd : ∀ y ∈ W, (S y).g.RealBounds (S y).F δ B)
    (eq : ∀ y ∈ W, (S y).f = periodicMetric (S y).g ∧
      (S y).P = periodicComponent (fun y => (S y).F) (1,0) y ∧
      (S y).Q = periodicComponent (fun y => (S y).F) (0,1) y) :
    ∃ r N μ L : ℝ, 0 < r ∧ r ≤ s ∧ 0 < μ ∧ 1 ≤ L ∧
      (∀ y ∈ W, (S y).Periodic ∧ ∀ v ∈ Newton.strip r, (S y).SampleAt N μ v) ∧
      ∀ x ∈ W, ∀ y ∈ W, y < x → ∀ v ∈ Newton.strip r,
        ‖(S x).sample v 0 1 - (S y).sample v 0 1‖ ≤ (x-y)*L := by
  obtain ⟨r,μ,pr,rs,pm,margin⟩ := h.narrow ps pd pb bd
  obtain ⟨N,_,cap,lip⟩ := (h.1.packet h.2.1 t).prod h.2.2.1
  have sub : Newton.strip r ⊆ Newton.strip s :=
    fun _ hz => ⟨hz.1.trans_le rs,hz.2.trans_le rs⟩
  have packet_eq (y) (hy : y ∈ W) (v : Angles) :
      ((S y).packet v,(S y).Q v) =
        let f := periodicMetric (S y).g
        let J := fun a => (S a).F
        ((f.a v,f.b v,f.c v,f.e v,periodicComponent J (1,0) y v,(t:ℂ)),
          periodicComponent J (0,1) y v) := by
    obtain ⟨a,b,c⟩ := eq y hy
    simp only [packet,a,b,c]
  refine ⟨r,N,μ,max 1 N,pr,rs,pm,le_max_left _ _,?_,?_⟩
  · intro y hy
    obtain ⟨_,per,_,pq,an⟩ := h.2.2.2 y hy
    obtain ⟨ef,ep,eq'⟩ := eq y hy
    constructor
    · refine ⟨ef.symm ▸ per,?_,?_⟩
      · rw [ep]
        exact pq _ (Or.inl rfl)
      rw [eq']
      exact pq _ (Or.inr rfl)
    intro v hv
    obtain ⟨⟨a,b,c,e⟩,ap,aq⟩ := an v (sub hv)
    have upper : ‖((S y).packet v,(S y).Q v)‖ ≤ N := by
      rw [packet_eq y hy]
      exact cap y hy v (sub hv)
    rw [Prod.norm_def,max_le_iff] at upper
    obtain ⟨mc,_,md⟩ := margin y hy v hv
    refine ⟨⟨⟨⟨?_,?_,?_⟩,?_⟩,?_,rfl⟩,?_⟩
    · rw [mem_closedBall,dist_zero_right]
      exact upper.1
    · change μ ≤ (Packet.before ((S y).packet v)).re
      unfold packet
      rw [ef,ep]
      have b₀ := md 0 le_rfl
      simp only [Complex.ofReal_zero,ComplexMetric.disc,ComplexMetric.level,mul_zero,add_zero] at b₀
      exact b₀
    · change μ ≤ (Packet.after ((S y).packet v)).re
      unfold packet
      rw [ef,ep]
      exact md t ht.1
    · change μ ≤ ‖(S y).f.c v‖
      rw [ef]
      exact mc
    · change (S y).Q v ∈ closedBall 0 N
      simpa only [mem_closedBall,dist_zero_right] using upper.2
    rw [ef,ep,eq']
    exact ⟨a.differentiableAt,b.differentiableAt,c.differentiableAt,e.differentiableAt,
      ap.differentiableAt,aq.differentiableAt⟩
  intro x hx y hy lt v hv
  have test : ‖((S x).packet v,(S x).Q v) - ((S y).packet v,(S y).Q v)‖ ≤ N*|x-y| := by
    rw [packet_eq x hx,packet_eq y hy]
    exact lip x hx y hy v (sub hv)
  rw [abs_of_pos (sub_pos.mpr lt),mul_comm] at test
  simpa [sample,Prod.norm_def] using test.trans
    (mul_le_mul_of_nonneg_left (le_max_right 1 N) (sub_pos.mpr lt).le)

end PlasmaLean.Circular.Construction.Flow.Persist
