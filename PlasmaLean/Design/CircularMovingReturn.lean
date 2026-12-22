/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpConstruction
public import PlasmaLean.Design.CircularMovingStack

/-! # Reduction of the return current problem to moving surface data -/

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

def ReturnData (R z : ℝ → ℝ → ℝ) (V : Set Space) (G : Space → Space)
    (η t a b β : ℝ) :=
  ∃ (γ δ D C r N m M σ : ℝ) (S : ℝ → MetricSheet t m M β),
    0 < γ ∧ 8192 * threeRatio D C r N (1/2) 2 m M * γ ≤ min η 1 ∧
    0 < δ ∧ (S a).U.HasPeriod b 0 ∧ 0 < D ∧ C*D < r ∧ 2*δ+|a-b| ≤ D ∧
    0 < m ∧ 0 < M ∧
    (∀ f ∈ threeWindow γ δ b, ∀ x ∈ threeWindow γ δ a, ∀ y ∈ threeWindow γ δ a,
      y < x → (S y).StrongPair (S x) D C r N f x y) ∧ σ ≠ 0 ∧
    ∀ᶠ x in 𝓝 a, x ∈ threeWindow γ δ a → 0 < σ*(x-a) →
      OuterRealization (S x) R z V G x

def CancellingReturn (R z : ℝ → ℝ → ℝ) (V : Set Space) (F G : Space → Space)
    (L μ P Q H a b β : ℝ) :=
  ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ x y : ℝ, |x-a| < h ∧ |y-b| < h ∧ x ≠ a ∧
    Irrational x ∧ Irrational y ∧
    (∃ γ : ℝ, 0 < γ ∧ x ∈ retained γ 3 ∧ y ∈ retained γ 3) ∧ ∃ A c : ℝ → ℝ → ℝ,
    EmbeddedTorus A c ∧ AnalyticOnNhd ℝ (torusMap A c) univ ∧
    closure (core R z) ⊆ core A c ∧
    Disjoint (range (torusMap A c)) (closure (core R z)) ∧
    (∀ l : ℝ, 0 < l → FieldTorus (l • G) A c x) ∧
    Nonempty (MarkedSeed (torusMap A c) (G ∘ torusMap A c) x β) ∧
    (∀ φ, meridional (torusMap A c) (L • G) φ = L*(2*π*β)) ∧
    AngledStack R z A c V F G L μ P Q H y 0

theorem ReturnData.solve {R z : ℝ → ℝ → ℝ} {V : Set Space} {F G : Space → Space}
    {η t a b β μ P Q H L : ℝ}
    (d : ReturnData R z V G η t a b β)
    (hp : 0 < η) (ha : a ∈ retained η 3) (hb : b ∈ retained η 3)
    (vf : VacuumField domain F) (vg : VacuumField V (L • G))
    (tf : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = F (torusMap R z y))
    (tgi : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = (L • G) (torusMap R z y))
    (pm : 0 < μ)
    (ji : ∀ y, ‖(L • G) (torusMap R z y)‖^2 = ‖F (torusMap R z y)‖^2 + 2*μ*(P-Q))
    (eq : L^2*t = μ*(Q-H))
    : CancellingReturn R z V F G L μ P Q H a b β := by
  obtain ⟨γ,δ,D,C,r,N,m,M,σ,S,pg,bd,pd,center,p,sm,wd,hm,hM,data,side,phys⟩ := d
  filter_upwards [moving_stack S hp ha hb pg bd pd center p sm wd hm hM data vf vg tf tgi pm ji eq
    side phys] with h ok
  obtain ⟨x,y,hx,hy,sg,e,rest⟩ := ok
  exact ⟨x,y,hx,hy,fun ex => by simp [ex] at sg,e.irrational₁,e.irrational₂,⟨γ,pg,e.mem.1.1,e.mem.2.1⟩,rest⟩

end PlasmaLean.Circular.Construction.Flow
