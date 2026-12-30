/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditOuterPinned

/-! # Simultaneous control of the physical sweep and its central metric -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped Interval
namespace ReferenceAudit

open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PhaseData Stress Metric Persist RotationSeries
open PlasmaLean.Circular.Construction.Flow.Cauchy
open Newton.OuterAudit

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {c : ℝ} {f : ℝ → ℝ} {r : ℝ}

theorem sweep_control (d : SectionWitness F R z ι) (o : IrrationalTorus p R z ι)
    (inside : ∀ t, d.Z t ∈ F.LaunchDomain) (vac : VacuumField domain (target p))
    (ak : AnalyticOnNhd ℝ (torusMap R z) univ) {δ : ℝ} (pδ : 0 < δ)
    (af : AnalyticOnNhd ℝ f univ) (pf : Function.Periodic f (2*π)) (pr : 0 < r)
    (eq : range (fun x => d.chart.C (x,f x)) = range d.Z) (sub : band f r ⊆ strip d)
    (pc : 0 < c) {γ s₀ C : ℝ} (pg : 0 < γ) (lg : γ ≤ 1) (ps : 0 < s₀) (pC : 0 < C) :
    let V := thickening δ (range (torusMap R z))
    ∃ s N h E ε : ℝ, 0 < s ∧ 1 ≤ N ∧ 0 < h ∧ 0 < E ∧ 0 < ε ∧
    ∀ {σ τ a l n : ℝ} {B₀ : Space → Space},
      |σ| = 1 → Exterior d f r τ → ConfiningCore B₀ R z a l →
      PeriodBranch d f r σ c V n → n ≤ ε →
      ∀ {t x r₀ β : ℝ} {B : Space → Space}, |x-ι| < 1/4 → 0 < r₀ → x ∈ retained γ 3 →
      ∀ tr : WindingTrace (torusMap R z) (target p ∘ torusMap R z) t x r₀ β,
      InverseControl tr.A s₀ → (∀ q, B (torusMap R z q) = tr.X q) → VacuumField V B →
      (∀ m ∈ V, ‖B m - target p m‖ ≤ n ∧ ‖fderiv ℝ B m - fderiv ℝ (target p) m‖ ≤ n) →
      ∃ H : ℝ ≃o ℝ, MovingBranch d V B f H r σ τ x β ∧
        ∃ (b D η : ℝ) (Y : ℝ → ℂ → Angles), PinnedLaunches d V B f H r σ τ x β γ b D η Y ∧
        let k := stripSurface d B Y
        ∃ (α : ℝ) (J : ℝ → Label), 0 < α ∧
          (∀ y ∈ threeWindow γ α x, ∃ a : MarkedSeed (k y) (B ∘ k y) y β, J y = a.F) ∧
          (MovingStraight k (threeWindow γ α x) h E ∧
            MovingStraight (fun y => B ∘ k y) (threeWindow γ α x) h E) ∧
          ((∀ p ∈ box, (induced (k x) (B ∘ k x)).det p ≤ C) →
            ∃ a : ℝ, 0 < a ∧ a ≤ α ∧
              ControlledData (threeWindow γ a x) (fun y => induced (k y) (B ∘ k y)) J s N) := by
  intro V
  obtain ⟨b,D,A,ε,pb,_,pa,pe,get⟩ :=
    launch_control d o inside vac ak pδ af pf pr eq sub pc pg lg ps
  obtain ⟨ρ,M,ε',pρ,pm,pe',flow⟩ := graph_flow d o inside vac pδ af.continuous pf eq
    (fun t => sub (by simp [band,pr])) (3*((|ι|+1)*π+π))
  obtain ⟨s,N,pw,pn,run⟩ := pinned_control (D := D) pb pa
    (show 0 < |ι|+1 by positivity) (half_pos pρ) pm pC
  obtain ⟨h,E,ph,pE,geo⟩ := pinned_straight (D := D) pb pa
    (show 0 < |ι|+1 by positivity) (half_pos pρ) pm
  refine ⟨s,N,h,E,min ε ε',pw,pn,ph,pE,lt_min pe pe',?_⟩
  intro σ τ a l n B₀ sg ex cc v cap t x r₀ β B ix pr₀ hx tr inv val vv bd
  obtain ⟨small,tiny⟩ := le_min_iff.mp cap
  obtain ⟨H,ah,low,branch,η,pη,Y,lift,slope⟩ :=
    get sg ex cc v small ix pr₀ hx tr inv val vv bd
  refine ⟨H,branch,b,D,η,Y,lift,?_⟩
  intro k
  obtain ⟨O,G,L,ag,al,ch,field,cover⟩ := flow B vv
    (fun y hy => ⟨(bd y hy).1.trans tiny,(bd y hy).2.trans tiny⟩) (H 0)
  have pin := lift.1
  obtain ⟨w,ω,mark⟩ := Metric.eventually_nhds_iff.mp lift.physical.2.1
  obtain ⟨α,pα,aw,close⟩ := pin.chart_near pg pη pb pρ (half_pos ω) hx ix ah low cover
  let W := threeWindow γ α x
  have seeds (y) (hy : y ∈ W) : ∃ J : Label, ∃ a : MarkedSeed (k y) (B ∘ k y) y β, J = a.F := by
    have near : dist y x < w := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (le_trans hy.2 aw) (half_lt_self ω)
    obtain ⟨a⟩ := mark near hy.1
    exact ⟨_,a,rfl⟩
  choose! J mk using seeds
  have ok := (v.1.1.1.1.1.1.1.1 B vv bd).2
  have sw (y) (hy : y ∈ W) := by
    obtain ⟨l,_,band⟩ := pin.2.1 _ (close y hy).1
    exact sweep_launch d vv (band_open af.continuous r) ok l.1.1 band l.1.2.2.2.1
  refine ⟨α,J,pα,mk,?_,?_⟩
  · exact geo hx pα pin (fun y hy => (close y hy).1) (fun y hy => slope _ (close y hy).1)
      (fun y hy => (close y hy).2.1) (fun y hy => (close y hy).2.2) ag al ch field sw mk
  exact run hx pα pin (fun y hy => (close y hy).1) (fun y hy => slope _ (close y hy).1)
    (fun y hy => (close y hy).2.1) (fun y hy => (close y hy).2.2) ag al ch field sw mk

end ReferenceAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
