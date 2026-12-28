/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakWindows

/-! # Uniform curvature constants before the choice of winding amplitude -/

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


theorem measured_tune_window (d : Settings) (κ A B J R : ℝ) {m M : ℝ}
    (pm : 0 < m) (pM : 0 < M) (pj : 0 ≤ J) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℝ in 𝓝[>] 0,
      ∀ (K : ℝ → Map3) (G : Space → Space) (η t a b β s r u ρ B₀ : ℝ),
      D = √t → |b-κ| < 1/4 →
      8192 * threeRatio D C r R (1/2) 2 m M * d.γ ≤ min η 1 →
      MeasuredAnalyticWindow K G d t a b β s r R m M A B J u ρ B₀ →
      MeasuredMetricWindow K G η d.γ t a b β s C r u ρ B₀ m M := by
  obtain ⟨σ,U,V,C,_,_,_,pc,ev⟩ := d.tune_moving κ A B J R pm pj
  refine ⟨C,pc,?_⟩
  filter_upwards [ev] with D good
  intro K G η t a b β s r u ρ B₀ eq near ratio win
  subst D
  obtain ⟨run,budget⟩ := good
  obtain ⟨δ,S,pδ,sm,cap,le,fit,margin,data⟩ := win
  refine ⟨δ,R,S,ratio,pδ,sm,le,pm,pM,fit,?_⟩
  intro f hf x hx y hy lt
  obtain ⟨Q,pq,lo,hi,get⟩ := data x hx y hy lt
  obtain ⟨h,tube⟩ := get run
  have dist : |f-b| ≤ δ := hf.2
  have close : |f-κ| ≤ 1 := by
    linarith [abs_sub_le f b κ]
  obtain ⟨w,cost⟩ := budget f ⟨hf.1,close⟩
  exact (cost Q hi).quadratic h pq lo hi (tube f hf) (margin y hy) (margin x hx)

theorem measured_metric_budget {η R B₀ d : ℝ} (pe : 0 < η) (pR : 0 < R) (pB₀ : 0 < B₀)
    (pd : 0 < d) (κ : ℝ) :
    ∃ γ j ρ B m M : ℝ, 0 < γ ∧ γ ≤ η ∧ γ ≤ 1 ∧ 0 < j ∧ 0 < ρ ∧ 0 < B ∧ 0 < m ∧ 0 < M ∧
    ∀ b N : ℝ, 0 < b → 1 ≤ N → ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
    ∀ {K : ℝ → Map3} {G : Space → Space} {α x y t β u : ℝ} {J : ℝ → Label},
      0 < α → 0 < u → x ∈ retained γ 3 → |x-κ| < 1/4 → |y-κ| < 1/4 →
      t ∈ Ioc (0:ℝ) 1 → √t < ε →
      (∀ i ∈ threeWindow γ α x, ∃ h : MarkedSeed (K i) (G ∘ K i) i β, J i = h.F) →
      ControlledData (threeWindow γ α x) (fun i => induced (K i) (G ∘ K i)) J b N →
      (induced (K x) (G ∘ K x)).RealBounds (J x) R B₀ →
      MeasuredMetricWindow K G η γ t x y β d C j u ρ B m M := by
  let ρ := R/2
  let B := 2*B₀
  let r := min d (ρ/2)
  have pρ : 0 < ρ := half_pos pR
  have pB : 0 < B := by unfold B; positivity
  have hr : r ∈ Ioc (0:ℝ) (ρ/2) := ⟨lt_min pd (half_pos pρ),min_le_right _ _⟩
  have pm : 0 < lower ρ B := by unfold lower; positivity
  have pM : 0 < upper B r := by have := hr.1; unfold upper; positivity
  let j := 1/upper B r
  have pj : 0 < j := by unfold j; positivity
  obtain ⟨γ,pg,le,lg,ratio⟩ := three_ratio_cap (R := 1/lower ρ B) pj pm pM pe
  refine ⟨γ,j,ρ,B,_,_,pg,le,lg,pj,pρ,pB,pm,pM,?_⟩
  intro b N pb pn
  obtain ⟨s,μ,ps,_,pμ,ach⟩ := controlled_achieved pb pρ pB hr.1 pn
  obtain ⟨w,ζ,ed,rad,cap,pζ,make⟩ := choose_window (r := r) (N := N) pρ pB pμ pn ps pg lg κ
  obtain ⟨A,pa,build⟩ := measured_uniform_window N pμ pn
  obtain ⟨C,pC,tune⟩ := measured_tune_window w κ A A A (1/lower ρ B) pm pM pa.le
  obtain ⟨ε,pε,ok⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (tune.and (ratio w.γ w.hp ed.le C)))
  refine ⟨C,min ε ζ,pC,lt_min pε pζ,?_⟩
  intro K G α x y t β u J pos pu hx ix iy ht tiny seed data base
  rw [← show 2*ρ = R by unfold ρ; ring,← show B/2 = B₀ by unfold B; ring] at base
  obtain ⟨rd,a,ap,au,as',win⟩ := ach hx pos pu (min_le_left d (ρ/2)) ⟨ht.1.le,ht.2⟩ seed data base
  obtain ⟨e,z⟩ := lt_min_iff.mp tiny
  have good := ok (y := √t) (by rw [Real.dist_eq,sub_zero,abs_of_pos (Real.sqrt_pos.2 ht.1)]; exact e)
    (Real.sqrt_pos.2 ht.1)
  have un := make K G ix iy ht z ap au as' rd win
  have an := build K G w rad cap pρ pB hr ht (by rwa [ed]) un
  rw [← ed]
  exact good.1 K G η t x y β d j u ρ B rfl iy good.2 an

end PlasmaLean.Circular.Construction.Flow
