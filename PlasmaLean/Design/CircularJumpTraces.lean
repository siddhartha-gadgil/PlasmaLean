/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpRealized

/-! # The two realized pressure fields and their exterior tori -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}

def DropTraces (D : SectionWitness F R z ι) (L μ p' q s t u x y r d β δ N h ε E g : ℝ) :=
  let K := torusMap R z
  let B := L • target p
  ∃ (a : WindingTrace K (target p ∘ K) t x r β) (b : WindingTrace K (target p ∘ K) u y d 0)
    (V W : Space → Space), 0 < δ ∧ 0 < ε ∧
    (∀ m, V (K m) = a.X m) ∧ (∀ m, W (K m) = b.X m) ∧
    Sheet p R z V δ L μ p' q ∧ Sheet p R z W ε L μ p' s ∧
    (∀ m, ‖(L • V) (K m)‖^2 = ‖B (K m)‖^2 + 2*μ*(p'-q) ∧
      ‖(L • W) (K m)‖^2 = ‖(L • V) (K m)‖^2 + 2*μ*(q-s)) ∧
    VacuumField (Metric.thickening δ (range K)) V ∧
    (∀ m ∈ Metric.thickening δ (range K), ‖V m - target p m‖ ≤ h^2*N ∧
      ‖fderiv ℝ V m - fderiv ℝ (target p) m‖ ≤ h^2*N) ∧
    VacuumField (Metric.thickening ε (range K)) W ∧
    (∀ m ∈ Metric.thickening ε (range K), ‖W m - target p m‖ ≤ u*E ∧
      ‖fderiv ℝ W m - fderiv ℝ (target p) m‖ ≤ u*E) ∧
    (∀ z (l : ℝ), g*h^2 ≤ ‖V (K z) - l • target p (K z)‖ ∧
      g*h^2 ≤ ‖V (K z) - l • W (K z)‖) ∧
    DropFamily D (Metric.thickening δ (range K)) V L μ p' q (Persist.offset D x) β ∧
    DropFamily D (Metric.thickening ε (range K)) W L μ p' s (Persist.offset D y) 0 ∧
    SolenoidalFamily D W μ p' q s
      (Metric.thickening δ (range K)) V L (Persist.offset D x) β ∧
    MarkedFamily D (Metric.thickening ε (range K)) W L (Persist.offset D y) 0 ∧
    ZeroPeriod K B ∧ ZeroPeriod K (L • W) ∧
    ∀ v, meridional K (L • V) v - meridional K B v = L*(2*π*β) ∧
      meridional K (L • W) v - meridional K (L • V) v = -(L*(2*π*β)) ∧
      meridional K (L • V) v - meridional K B v ≠ 0 ∧
      meridional K (L • W) v - meridional K (L • V) v ≠ 0


theorem drop_traces (D : SectionWitness F R z ι) {f : ℝ → ℝ}
    {L μ P Q H t u x y r d β δ N h ε E g η σ c ρ τ : ℝ}
    (pm : 0 < μ) (pl : 0 < L) (o : IrrationalTorus p R z ι) (sg : |σ| = 1) (st : |τ| = 1) (ex : Exterior D f ρ τ)
    {a₀ ε₀ : ℝ} {B₀ : Space → Space} (cc : ConfiningCore B₀ R z a₀ ε₀)
    (inside : ∀ t, D.Z t ∈ F.LaunchDomain)
    (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (af : AnalyticOnNhd ℝ f univ) (pf : Function.Periodic f (2*π)) (rad : 0 < ρ)
    (eq : range (fun t => D.chart.C (t,f t)) = range D.Z)
    (sub : band f ρ ⊆ Persist.strip D) (pc : 0 < c)
    (v : PeriodBranch D f ρ σ c (thickening δ (range (torusMap R z))) (h^2*N))
    (w : PeriodBranch D f ρ σ c (thickening ε (range (torusMap R z))) (u*E))
    (ix : |x-ι| < 1/4) (iy : |y-ι| < 1/4) (pr : 0 < r) (pd : 0 < d)
    (pe : 0 < η) (le : η ≤ 1)
    (fx : Persist.offset D x / (2*π) ∈ CoilControl.retained η 3)
    (fy : Persist.offset D y / (2*π) ∈ CoilControl.retained η 3)
    (tr : SeparatedTraces p R z L μ P Q H t u x y r d β δ N h ε E g) :
    DropTraces D L μ P Q H t u x y r d β δ N h ε E g := by
  obtain ⟨a,b,V,W,i,j,av,bw,sv,sw,norm,vv,bv,vw,bw',dist,sol,marked,zero,zw,period⟩ :=
    balanced_traces D pm pl o sg st ex cc inside ak af pf rad eq v w ix iy pr pd pe le fx fy tr
  refine ⟨a,b,V,W,i,j,av,bw,sv,sw,norm,vv,bv,vw,bw',dist,
    branch_drop D pm pl o sg st ex cc inside ak af pf rad eq sub pc v ix pr pe fx a i av sv vv bv
      (fun m => (norm m).1),
    branch_drop D pm pl o sg st ex cc inside ak af pf rad eq sub pc w iy pd pe fy b j bw sw vw bw' ?_,
    sol,marked,zero,zw,period⟩
  intro m
  rw [(norm m).2,(norm m).1]
  ring

end PlasmaLean.Circular.Construction.Flow
