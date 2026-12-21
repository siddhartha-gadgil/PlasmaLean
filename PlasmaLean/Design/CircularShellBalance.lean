/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShellSolenoidal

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

def BalancedTraces (D : SectionWitness F R z ι) (L μ p' q s t u x y r d β δ N h ε E g : ℝ) :=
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
    SolenoidalFamily D W μ p' q s
      (Metric.thickening δ (range K)) V L (Persist.offset D x) β ∧
    MarkedFamily D (Metric.thickening ε (range K)) W L (Persist.offset D y) 0 ∧
    ZeroPeriod K B ∧ ZeroPeriod K (L • W) ∧
    ∀ v, meridional K (L • V) v - meridional K B v = L*(2*π*β) ∧
      meridional K (L • W) v - meridional K (L • V) v = -(L*(2*π*β)) ∧
      meridional K (L • V) v - meridional K B v ≠ 0 ∧
      meridional K (L • W) v - meridional K (L • V) v ≠ 0


theorem balanced_traces (D : SectionWitness F R z ι) {f : ℝ → ℝ}
    {L μ P Q H t u x y r d β δ N h ε E g η σ c ρ τ : ℝ}
    (pm : 0 < μ) (pl : 0 < L) (o : IrrationalTorus p R z ι) (sg : |σ| = 1) (st : |τ| = 1) (ex : Exterior D f ρ τ)
    {a₀ ε₀ : ℝ} {B₀ : Space → Space} (cc : ConfiningCore B₀ R z a₀ ε₀)
    (inside : ∀ t, D.Z t ∈ F.LaunchDomain)
    (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (af : AnalyticOnNhd ℝ f univ) (pf : Function.Periodic f (2*π)) (rad : 0 < ρ)
    (eq : range (fun t => D.chart.C (t,f t)) = range D.Z)
    (v : PeriodBranch D f ρ σ c (thickening δ (range (torusMap R z))) (h^2*N))
    (w : PeriodBranch D f ρ σ c (thickening ε (range (torusMap R z))) (u*E))
    (ix : |x-ι| < 1/4) (iy : |y-ι| < 1/4) (pr : 0 < r) (pd : 0 < d)
    (pe : 0 < η) (le : η ≤ 1)
    (fx : Persist.offset D x / (2*π) ∈ CoilControl.retained η 3)
    (fy : Persist.offset D y / (2*π) ∈ CoilControl.retained η 3)
    (tr : SeparatedTraces p R z L μ P Q H t u x y r d β δ N h ε E g) :
    BalancedTraces D L μ P Q H t u x y r d β δ N h ε E g := by
  obtain ⟨a,b,V,W,i,j,av,bw,sv,sw,norm,vv,bv,vw,bw',dist,zero,zw,period⟩ := tr
  obtain ⟨A,aa,_,da,la,fl⟩ := v.2 t x r β a ix pr V vv bv av
  obtain ⟨C,ac,_,dc,lc,gl⟩ := w.2 u y d 0 b iy pd W vw bw' bw
  have tv := (v.1.1.1.1.1.1.1.1 V vv bv).2
  have tw := (w.1.1.1.1.1.1.1.1 W vw bw').2
  have graph (G : ℝ ≃o ℝ) :
      range (D.chart.C ∘ fun t => (G t,f (G t))) = range D.Z := by
    rw [← eq]
    exact G.surjective.range_comp (fun t => D.chart.C (t,f t))
  have cv := self_subset_thickening i (range (torusMap R z))
  have cw := self_subset_thickening j (range (torusMap R z))
  refine ⟨a,b,V,W,i,j,av,bw,sv,sw,norm,vv,bv,vw,bw',dist,
    solenoidal_family D o sv.1 pm zw ?_ (fun m => (norm m).1) vv vw cw ?_ ?_ (marked_family D o sg st ex vv cc af pf rad aa da la cv tv
      (original_range D inside o ak a pr vv cv av (graph A) _) (CoilControl.retained_irrational pe fx) pl ?_ (fl η pe le fx)),
    marked_family D o sg st ex vw cc af pf rad ac dc lc cw tw
      (original_range D inside o ak b pd vw cw bw (graph C) _) (CoilControl.retained_irrational pe fy) pl (by rw [mul_zero,mul_zero]; exact zw 0) (gl η pe le fy),
    zero,zw,period⟩
  · intro m
    obtain ⟨v,w,_,eq',_⟩ := a.flow m
    exact ⟨L • (v,w),by rw [map_smul,Pi.smul_apply,av,eq']⟩
  · intro m
    obtain ⟨v,w,_,eq',_⟩ := b.flow m
    exact ⟨(v,w),by rw [bw]; exact eq'⟩
  · rintro _ ⟨m,rfl⟩
    exact (norm m).2
  have z0 : meridional (torusMap R z) (L • target p) 0 = 0 := zero 0
  simpa only [z0,sub_zero] using (period 0).1

end PlasmaLean.Circular.Construction.Flow
