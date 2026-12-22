/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingControlledData

/-! # A fixed range of real and complex metric coefficients -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

open CoilControl

open MetricData.RealBounds

open MetricSheet

theorem controlled_window {ρ B r s N : ℝ} (ps : 0 < s) (pρ : 0 < ρ) (pb : 0 < B)
    (pr : 0 < r) (pn : 1 ≤ N) :
    ∃ u μ : ℝ, 0 < u ∧ u ≤ s ∧ 0 < μ ∧
    ∀ {K : ℝ → Map3} {G : Space → Space} {W : Set ℝ} {J : ℝ → Label} {t β : ℝ},
      W.Nonempty → t ∈ Icc (0:ℝ) 1 →
      (∀ x ∈ W, ∃ h : MarkedSeed (K x) (G ∘ K x) x β, J x = h.F) →
      ControlledData W (fun y => induced (K y) (G ∘ K y)) J s N →
      (∀ y ∈ W, (induced (K y) (G ∘ K y)).RealBounds (J y) ρ B) →
      SampleWindow K G W t β ρ B r N μ N u := by
  have pN : 0 ≤ N := zero_le_one.trans pn
  obtain ⟨u,μ,pu,us,pm,margin⟩ := controlled_narrow ps pρ pb pN
  refine ⟨u,μ,pu,us,pm,?_⟩
  intro K G W J t β ne ht mark data bd
  have marg := margin data bd
  have get (y) (hy : y ∈ W) :
      ∃ S : MetricSheet t (lower ρ B) (upper B r) β,
        S.g = induced (K y) (G ∘ K y) ∧ S.F = J y ∧ S.r = r ∧
        S.f = periodicMetric S.g ∧ S.P = periodicComponent J (1,0) y ∧
        S.Q = periodicComponent J (0,1) y := by
    obtain ⟨h,e⟩ := mark y hy
    obtain ⟨ext,_,lift,_⟩ := data.1.2.2.2 y hy
    have real := bd y hy
    rw [e] at real lift
    exact ⟨sheet h real pρ pb ht pr ext lift,rfl,e.symm,rfl,rfl,rfl,rfl⟩
  obtain ⟨x,hx⟩ := ne
  have : Nonempty (MetricSheet t (lower ρ B) (upper B r) β) := ⟨(get x hx).choose⟩
  choose! S hs using get
  have real (y) (hy : y ∈ W) : (S y).g.RealBounds (S y).F ρ B := by
    rw [(hs y hy).1,(hs y hy).2.1]
    exact bd y hy
  obtain ⟨data,⟨ba,la⟩,⟨bb,lb⟩,⟨bc,lc⟩,⟨be,le⟩,⟨bp,lp⟩,⟨bq,lq⟩⟩ := data
  have sub : Newton.strip u ⊆ Newton.strip s :=
    fun _ hz => ⟨hz.1.trans_le us,hz.2.trans_le us⟩
  have packet_eq (y) (hy : y ∈ W) (v : Angles) :
      ((S y).packet v,(S y).Q v) =
        let f := periodicMetric (induced (K y) (G ∘ K y))
        ((f.a v,f.b v,f.c v,f.e v,periodicComponent J (1,0) y v,(t:ℂ)),
          periodicComponent J (0,1) y v) := by
    obtain ⟨a,_,_,b,c,e⟩ := hs y hy
    simp only [packet,b,c,e,a]
  refine ⟨S,?_,?_⟩
  · intro y hy
    obtain ⟨_,per,_,pq,an⟩ := data.2.2.2 y hy
    obtain ⟨g,w,j,ef,ep,eq'⟩ := hs y hy
    rw [g] at ef
    refine ⟨g,j,real y hy,by rw [w]; exact mark y hy,?_,?_⟩
    · refine ⟨ef.symm ▸ per,?_,?_⟩
      · rw [ep]
        exact pq _ (Or.inl rfl)
      rw [eq']
      exact pq _ (Or.inr rfl)
    intro v hv
    obtain ⟨⟨a,b,c,e⟩,ap,aq⟩ := an v (sub hv)
    have upper : ‖((S y).packet v,(S y).Q v)‖ ≤ N := by
      rw [packet_eq y hy]
      simp only [Prod.norm_def,max_le_iff,Complex.norm_real,Real.norm_eq_abs]
      exact ⟨⟨ba y hy v (sub hv),bb y hy v (sub hv),bc y hy v (sub hv),be y hy v (sub hv),
        bp y hy v (sub hv),(abs_of_nonneg ht.1).le.trans (ht.2.trans pn)⟩,bq y hy v (sub hv)⟩
    rw [Prod.norm_def,max_le_iff] at upper
    obtain ⟨mc,_,md⟩ := marg y hy v hv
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
    simp only [Prod.mk_sub_mk,Prod.norm_def,max_le_iff,sub_self,norm_zero]
    exact ⟨⟨la x hx y hy v (sub hv),lb x hx y hy v (sub hv),lc x hx y hy v (sub hv),
      le x hx y hy v (sub hv),lp x hx y hy v (sub hv),by positivity⟩,lq x hx y hy v (sub hv)⟩
  rw [abs_of_pos (sub_pos.mpr lt),mul_comm] at test
  simpa [sample,Prod.norm_def] using test

end PlasmaLean.Circular.Construction.Flow
