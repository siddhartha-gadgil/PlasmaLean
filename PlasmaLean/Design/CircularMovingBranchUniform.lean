/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingBranch
public import PlasmaLean.Design.CircularMovingAlign

/-! # Simultaneous selection of nearby physical tori and their induced metrics -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PhaseData Stress

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space} {σ c τ β x : ℝ}
  {f : ℝ → ℝ} {r : ℝ} {H : ℝ ≃o ℝ} {d : SectionWitness F R z ι}

open CoilControl

namespace MovingBranch
variable (h : MovingBranch d V B f H r σ τ x β)
include h

theorem select {γ : ℝ} (pg : 0 < γ) :
    ∃ Z : ℝ → ℝ → Plane, Z x = d.chart.C ∘ (fun t => (H t,f (H t))) ∧
      ∀ ξ : ℝ, 0 < ξ → ∀ᶠ y in 𝓝 x, y ∈ retained γ 3 →
        MovingLaunch d V B y β (Z y) ∧
        (0 < -(τ*σ)*(y-x) →
          C1Move (sweptMap B (Z x) (offset d x) d.k) (sweptMap B (Z y) (offset d y) d.k) ξ ∧
          ShellControl d V B (Z y) (offset d y) ∧
          Disjoint (sweepRange B (Z y) (offset d y) d.k) (closure (core R z))) := by
  classical
  obtain ⟨center,_,_,_,_,_,_,near,go⟩ := h
  obtain ⟨D,_,curves⟩ := near γ pg
  obtain ⟨S,hs,all⟩ := curves.exists_mem
  choose! Y ly ord using all
  let C := d.chart.C ∘ (fun t => (H t,f (H t)))
  let Z := fun y => if y = x then C else d.chart.C ∘ Y y
  have zx : Z x = C := ite_eq_left rfl
  refine ⟨Z,zx,?_⟩
  intro ξ px
  obtain ⟨δ,pδ,run⟩ := go ξ px
  have c₁ : Continuous (fun y => |offset d y-offset d x|) := by unfold offset; fun_prop
  have c₂ : Continuous (fun y => D*|offset d y-offset d x|) := by unfold offset; fun_prop
  have sm : ∀ᶠ y in 𝓝 x, |offset d y-offset d x| < δ ∧ D*|offset d y-offset d x| < δ :=
    (c₁.continuousAt.eventually (gt_mem_nhds (by simp [pδ]))).and
      (c₂.continuousAt.eventually (gt_mem_nhds (by simp [pδ])))
  filter_upwards [hs,sm] with y hy small
  intro fy
  rw [zx]
  by_cases e : y = x
  · subst y
    rw [zx]
    exact ⟨center,fun bad => by simp at bad⟩
  rw [show Z y = d.chart.C ∘ Y y from ite_eq_right e]
  exact run small.1 small.2 (retained_irrational pg (retained_offset d fy))
    (ly y hy e fy) (ord y hy e fy)

theorem physical {γ : ℝ} (pg : 0 < γ) :
    ∃ K : ℝ → Map3, K x = sweptMap B (d.chart.C ∘ fun t => (H t,f (H t))) (offset d x) d.k ∧
      (∀ᶠ y in 𝓝 x, y ∈ retained γ 3 → Nonempty (MarkedSeed (K y) (B ∘ K y) y β)) ∧
      (∀ ξ : ℝ, 0 < ξ → ∀ᶠ y in 𝓝 x, y ∈ retained γ 3 → 0 < -(τ*σ)*(y-x) →
        C1Move (K x) (K y) ξ ∧ Disjoint (range (K y)) (closure (core R z))) ∧
      ∀ {t m M δ : ℝ} (S : ℝ → MetricSheet t m M β),
      (∀ᶠ y in 𝓝 x, y ∈ threeWindow γ δ x → 0 < -(τ*σ)*(y-x) →
        (S y).g = induced (K y) (B ∘ K y)) →
      ∀ᶠ y in 𝓝 x, y ∈ threeWindow γ δ x → 0 < -(τ*σ)*(y-x) →
        OuterRealization (S y) R z V B y := by
  obtain ⟨Z,zx,get⟩ := h.select pg
  refine ⟨fun y => sweptMap B (Z y) (offset d y) d.k,by simp only [zx],?_,?_,?_⟩
  · filter_upwards [get 1 one_pos] with y hy
    exact fun fy => (hy fy).1.2
  · intro ξ px
    filter_upwards [get ξ px] with y hy
    intro fy side
    obtain ⟨move,_,dis⟩ := (hy fy).2 side
    exact ⟨move,dis⟩
  · intro t m M δ S fit
    filter_upwards [get 1 one_pos,fit] with y hy eq
    intro fy side
    exact (hy fy.1).1.outer ((hy fy.1).2 side).2.1 ((hy fy.1).2 side).2.2 _ (eq fy side)

theorem aligned {t r₀ : ℝ} {G : Map3} (inside : ∀ u, d.Z u ∈ F.LaunchDomain)
    (o : IrrationalTorus p R z ι) (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (a : WindingTrace (torusMap R z) G t x r₀ β) (pr : 0 < r₀)
    (vac : VacuumField V B) (cov : range (torusMap R z) ⊆ V)
    (val : ∀ q, B (torusMap R z q) = a.X q) (irr : Irrational (offset d x / (2*π))) :
    ∃ (a' : WindingTrace (torusMap R z) G t x r₀ β) (g : Label), a'.X = a.X ∧
      AnalyticOnNhd ℝ g univ ∧ (∀ q : Plane, a'.A (g q,q.2) = q.1) ∧
      (∀ q : Plane, g (a'.A q,q.2) = q.1) ∧
      sweptMap B (d.chart.C ∘ fun t => (H t,f (H t))) (offset d x) d.k = torusMap R z ∘ relabel g := by
  obtain ⟨_,rz,cz,pz,ret,_⟩ := h
  exact swept_labels d inside o ak a pr vac cov val irr cz pz rz ret

end MovingBranch
end Persist
end PlasmaLean.Circular.Construction.Flow
