/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelLaunchZone
public import PlasmaLean.Design.CircularMovingGraphRelKineticWall

/-! # Two-cell launch for the six-species kinetic evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Flight.Species
open Fields Set MeasureTheory Filter Topology Metric Mild
open scoped ENNReal

open Kernel Real
open PlasmaLean.Circular.Construction.Flow.Persist.Burn


open GraphMetric

structure Start (q : Fin 6 → ℝ) (M P R : ℝ) (w : Total) : Prop where
  box : Box M w
  two : MemLp (⇑w) 2 ν
  spatial : ∀ᵐ z ∂ν, z.1 ∉ closedBall 0 R → w z = 0
  momentum : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 P → w z = 0
  neutral : ∀ᵐ x, density q w x = 0

theorem Start.l2 {q : Fin 6 → ℝ} {M P R : ℝ} {w : Total} (h : Start q M P R w) :
    ∃ u : Lp ℝ 2 ν, ⇑u =ᵐ[ν] ⇑w := ⟨h.two.toLp _,h.two.coeFn_toLp⟩

theorem Start.nogauss {q : Fin 6 → ℝ} {M P R : ℝ} {w : Total} (h : Start q M P R w)
    (φ : MaxwellGroup.ScalarTest) : charge q w φ = 0 := by
  rw [charge_density]
  exact integral_eq_zero_of_ae (h.neutral.mono fun x e => by simp [e])

theorem seed_scales {q : Fin 6 → ℝ} (u v : Seed q) {A O : Set Space}
    (ma : MeasurableSet A) (mo : MeasurableSet O) (i : A ⊆ O)
    (bo : Bornology.IsBounded O) :
    ∃ M P R : ℝ, 0 < M ∧ 0 < P ∧ 0 < R ∧ ∀ L : ℝ, 0 < L →
      ∃ w : Total, Start q M P (L*R) w ∧
        ⇑w =ᵐ[ν] (fun z => Seed.piece u v A O (Dilation.back L z.1,z.2)) := by
  obtain ⟨M,P,pm,pp,b⟩ := Seed.limits u v A O
  obtain ⟨R,pr,r⟩ := bo.subset_closedBall_lt 0 0
  refine ⟨M,P,R,pm,pp,pr,fun L pl => ?_⟩
  have c : Measurable (Dilation.back L) := by unfold Dilation.back; fun_prop
  have fit : Dilation.back L ⁻¹' O ⊆ closedBall 0 (L*R) := by
    intro x h
    have k := r h
    rw [mem_closedBall_zero_iff,Dilation.back,norm_smul,Real.norm_of_nonneg
      (inv_nonneg.mpr pl.le),inv_mul_le_iff₀ pl] at k
    exact mem_closedBall_zero_iff.mpr k
  obtain ⟨w,e,t,n,_⟩ := Seed.launch u v _ _ (c ma) (c mo)
    (preimage_mono i) (isBounded_closedBall.subset fit)
  have eq : ⇑w =ᵐ[ν] (fun z => Seed.piece u v A O (Dilation.back L z.1,z.2)) := by
    refine e.trans (Eventually.of_forall fun z => ?_)
    rfl
  refine ⟨w,⟨?_,t,?_,?_,n⟩,eq⟩
  · exact eq.mono fun z h => h.symm ▸ (b _).1
  · exact eq.mono fun z h j => h.trans (Seed.eq_vacant u v A O (Dilation.back L z.1) (mt (@fit _) j) i _)
  · exact eq.mono fun z h j => h.trans ((b (Dilation.back L z.1,z.2)).2 j)


open CoilControl Axis Forms PhaseData CoilControl.SmoothBoundary

variable {a : Preparation} {c : ℝ} (x : Zone a c 1) (y : Zone a c 0.9)

def Agrees (A O : Set Space) (d L : ℝ) (w : Total) :=
  ∀ᵐ z ∂ν, (Dilation.back L z.1 ∈ A → w z = distribution x d z.2) ∧
    (Dilation.back L z.1 ∈ O \ A → w z = distribution y (d*0.9) z.2) ∧
    (Dilation.back L z.1 ∉ O → w z = 0)

theorem torus_launch {K : Set Space} {l : ℝ} {j : Jet K 0}
    {A B D G : AnglePoint → Space} (v : TraceVacuum l j A B D G)
    (e d : ℝ) (hd : 0 < d) :
    ∃ M P R : ℝ, 0 < M ∧ 0 < P ∧ 0 < R ∧ ∀ L : ℝ, 0 < L →
      ∃ w : Total, Start (charges e) M P (L*R) w ∧
        Agrees x y (core v.R v.z) (core v.S v.w) d L w := by
  let u := initialSeed x e d hd.le
  let a := initialSeed y e (d*0.9) (by positivity)
  obtain ⟨M,P,R,m,p,r,g⟩ := seed_scales u a v.dom.oi.measurableSet
    v.dom.oo.measurableSet v.dom.nested (v.dom.co.isBounded.subset subset_closure)
  refine ⟨M,P,R,m,p,r,fun L pl => ?_⟩
  obtain ⟨w,s,h⟩ := g L pl
  refine ⟨w,s,?_⟩
  filter_upwards [h] with z eq
  exact ⟨fun j => eq.trans (Seed.eq_inner _ _ _ _ _ j _),
    fun j => eq.trans (Seed.eq_outer _ _ _ _ _ j _),
    fun j => eq.trans (Seed.eq_vacant _ _ _ _ _ j v.dom.nested _)⟩
