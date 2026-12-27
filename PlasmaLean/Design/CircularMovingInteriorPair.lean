/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingInterior

/-! # Two strictly interior magnetic tori for any extension of the core field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData

variable {p : Poly} {R z S w : ℝ → ℝ → ℝ} {a b ε ι : ℝ}

theorem SmallInterior.inside (sm : SmallInterior p) (hh : IsHarmonic p)
    (ap : 0 < a) {B : Space → Space} (c : ConfiningCore B R z a ε) :
    ∃ (A h : ℝ → ℝ → ℝ) (ω γ : ℝ), IrrationalTorus p A h ω ∧
      AnalyticOnNhd ℝ (torusMap A h) univ ∧ 0 < γ ∧ γ ≤ 1 ∧
      ω ∈ CoilControl.retained (2*γ) 1 ∧
      closure (core A h) ⊆ core R z ∧ range (torusMap A h) ⊆ core R z ∧
      core A h ⊂ core R z := by
  let r := min (a/2) (1/2)
  have pr : 0 < r := lt_min (half_pos ap) (by norm_num)
  have ra : r < a := (min_le_left _ _).trans_lt (half_lt_self ap)
  have rl : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨A,h,ω,γ,tor,an,pg,lg,ret,_,rad⟩ := sm r pr
  obtain ⟨m,pm,lo⟩ := attained_radius tor rad
  have cf := confining_core hh tor pm lo (fun q => (rad q).2) rl one_pos
  have cl : closure (core A h) ⊆ {x | Metric.infDist x mirrorAxis ≤ r} :=
    closure_minimal (fun _ hx => (show Metric.infDist _ mirrorAxis < r from cf.outer hx).le)
      (isClosed_le (Metric.continuous_infDist_pt _) continuous_const)
  have inside : closure (core A h) ⊆ core R z :=
    fun _ hx => c.inner (lt_of_le_of_lt (cl hx) ra)
  have surf : range (torusMap A h) ⊆ core R z := by
    rintro _ ⟨q,rfl⟩
    exact c.inner ((rad q).2.trans ra)
  refine ⟨A,h,ω,γ,tor,an,pg,lg,ret,inside,surf,subset_closure.trans inside,?_⟩
  intro sub
  have q : torusMap A h 0 ∈ range (torusMap A h) := mem_range_self _
  exact pathComponentIn_subset (sub (surf q)) q

theorem IrrationalTorus.on_core (tor : IrrationalTorus p R z ι)
    (sub : range (torusMap R z) ⊆ core S w) {L : ℝ} (pl : 0 < L)
    {B : Space → Space} (eq : EqOn B (L • target p) (core S w)) :
    FieldTorus B R z ι := by
  have c := tor.2.1 L pl
  refine { c with flow := ?_ }
  intro θ φ
  obtain ⟨l,hl⟩ := c.flow θ φ
  have e : B (cylPoint (R θ φ) φ (z θ φ)) = (L • target p) (cylPoint (R θ φ) φ (z θ φ)) :=
    eq (sub (mem_range_self (θ,φ)))
  exact ⟨l,by rw [e]; exact hl⟩

theorem SmallInterior.pair (sm : SmallInterior p) (hh : IsHarmonic p) (ap : 0 < a)
    (tor : IrrationalTorus p R z ι) {B₀ : Space → Space}
    (c : NestedCores B₀ R z S w a b ε) :
    ∃ (A h : ℝ → ℝ → ℝ) (ω γ : ℝ), IrrationalTorus p A h ω ∧
      AnalyticOnNhd ℝ (torusMap A h) univ ∧ 0 < γ ∧ γ ≤ 1 ∧
      ω ∈ CoilControl.retained (2*γ) 1 ∧ PairC1 p A h R z ω ι ∧
      closure (core A h) ⊆ core R z ∧ range (torusMap A h) ⊆ core R z ∧
      core A h ⊂ core R z ∧
      Disjoint (range (torusMap A h)) (range (torusMap R z)) ∧
      range (torusMap A h) ⊆ core S w ∧ range (torusMap R z) ⊆ core S w ∧
      ∀ L : ℝ, 0 < L → ∀ B : Space → Space, EqOn B (L • target p) (core S w) →
        FieldTorus B A h ω ∧ FieldTorus B R z ι := by
  obtain ⟨A,h,ω,γ,i,an,pg,lg,ret,cl,surf,strict⟩ := sm.inside hh ap c.inner
  have sub := surf.trans c.strict.1
  exact ⟨A,h,ω,γ,i,an,pg,lg,ret,pair_c1 hh i tor,cl,surf,strict,
    disjoint_left.mpr (fun _ hx => pathComponentIn_subset (surf hx)),sub,c.surface_inside,
    fun _ pl _ eq => ⟨i.on_core sub pl eq,tor.on_core c.surface_inside pl eq⟩⟩

end PlasmaLean.Circular.Construction.Flow
