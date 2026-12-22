/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpBranch

/-! # The second jump on either realized vacuum branch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open Stress PhaseData
variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {B : Space → Space} (D : SectionWitness F R z ι)

theorem branch_drop {f : ℝ → ℝ} {L μ P Q t x r β δ N η σ c ρ τ : ℝ}
    (pm : 0 < μ) (pl : 0 < L) (o : IrrationalTorus p R z ι)
    (sg : |σ| = 1) (st : |τ| = 1) (ex : Exterior D f ρ τ)
    {a₀ ε₀ : ℝ} {B₀ : Space → Space} (cc : ConfiningCore B₀ R z a₀ ε₀)
    (inside : ∀ t, D.Z t ∈ F.LaunchDomain)
    (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (af : AnalyticOnNhd ℝ f univ) (pf : Function.Periodic f (2*π)) (rad : 0 < ρ)
    (eq : range (fun t => D.chart.C (t,f t)) = range D.Z)
    (sub : band f ρ ⊆ strip D) (pc : 0 < c)
    (v : PeriodBranch D f ρ σ c (thickening δ (range (torusMap R z))) N)
    (ix : |x-ι| < 1/4) (pr : 0 < r) (pe : 0 < η)
    (fx : Persist.offset D x / (2*π) ∈ CoilControl.retained η 3)
    (a : WindingTrace (torusMap R z) (target p ∘ torusMap R z) t x r β)
    (pd : 0 < δ) (av : ∀ m, B (torusMap R z m) = a.X m)
    (sv : Sheet p R z B δ L μ P Q)
    (vv : VacuumField (thickening δ (range (torusMap R z))) B)
    (bv : ∀ m ∈ thickening δ (range (torusMap R z)), ‖B m - target p m‖ ≤ N ∧
      ‖fderiv ℝ B m - fderiv ℝ (target p) m‖ ≤ N)
    (ji : ∀ y, ‖(L • B) (torusMap R z y)‖^2 = ‖(L • target p) (torusMap R z y)‖^2 + 2*μ*(P-Q)) :
    DropFamily D (thickening δ (range (torusMap R z))) B L μ P Q (offset D x) β := by
  obtain ⟨A,aa,_,da,la,prep,hit⟩ := v.1.1.1.1.2 t x r β a ix pr B vv bv av
  have tv := (v.1.1.1.1.1.1.1.1 B vv bv).2
  have graph : range (D.chart.C ∘ fun t => (A t,f (A t))) = range D.Z := by
    rw [← eq]
    exact A.surjective.range_comp (fun t => D.chart.C (t,f t))
  have cv := self_subset_thickening pd (range (torusMap R z))
  refine drop_family D o sv.1 sv.2.1 pm pl ?_ ji
    (jump_family D o sg st ex vv cc af pf rad aa da la cv tv
      (original_range D inside o ak a pr vv cv av graph _) (CoilControl.retained_irrational pe fx)
      pl ?_ pe fx pc prep hit inside ak eq sub (sweep_cover D inside o ak a pr vv cv av))
  · intro m
    obtain ⟨v,w,_,eq',_⟩ := a.flow m
    exact ⟨L • (v,w),by rw [map_smul,Pi.smul_apply,av,eq']⟩
  unfold meridional
  simp_rw [Pi.smul_apply,av]
  exact a.period L 0

end Persist

end PlasmaLean.Circular.Construction.Flow
