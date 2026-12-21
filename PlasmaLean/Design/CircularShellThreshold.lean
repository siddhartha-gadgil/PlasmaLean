/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShellClose

/-! # Central parametrization and the displacement threshold for a closed shell -/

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

open PhaseData Stress
variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space} {σ c ω : ℝ} {S : Set Plane}
  {Y : ℝ → Plane} (d : SectionWitness F R z ι)

def ShellControl (V : Set Space) (B : Space → Space) (Z : ℝ → Plane) (ω : ℝ) :=
  let A := sweepR B Z ω d.k
  let b := sweepZ B Z ω d.k
  closure (core R z) ⊆ core A b ∧
    ∀ W : Set Space, range (torusMap A b) ⊆ W → StackDomains R z A b domain V W

theorem fine_threshold {ξ : ℝ} (px : 0 < ξ) {f : ℝ → ℝ} {H : ℝ ≃o ℝ} {Ω r a ε : ℝ} {B₀ : Space → Space}
    (h : IrrationalTorus p R z ι) (cc : ConfiningCore B₀ R z a ε)
    (af : AnalyticOnNhd ℝ f univ) (pf : Function.Periodic f (2*π)) (pr : 0 < r)
    (ah : AnalyticOnNhd ℝ (fun t => H t) univ) (dh : ∀ t, H (t+2*π) = H t+2*π)
    (low : ∀ t, deriv (fun u => H u) t ∈ Icc (1/4:ℝ) 3)
    (vac : VacuumField V B) (cov : range (torusMap R z) ⊆ V)
    (ok : ∀ q ∈ band f r, Travels V B (2*π) (d.chart.C q) ∧ Twists d (back B (2*π)) σ c q)
    (eq : sweepRange B (d.chart.C ∘ fun t => (H t,f (H t))) Ω d.k = range (torusMap R z))
    (irr : Irrational (Ω/(2*π))) (fl : PeriodFlanks d V B f H Ω σ r) :
    SweptTorus V B (d.chart.C ∘ fun t => (H t,f (H t))) Ω d.k ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ {ω : ℝ} {Z : ℝ → Plane} {u : ℝ}, |ω-Ω| < δ → u < δ →
      LiftCurve (lifted d (back B (2*π))) H (f ∘ H) ω u Z → (∀ t, Z t ∈ band f r) →
      SweptTorus V B (d.chart.C ∘ Z) ω d.k →
      Disjoint (sweepRange B (d.chart.C ∘ Z) ω d.k) (closure (core R z)) →
      ShellControl d V B (d.chart.C ∘ Z) ω ∧
      C1Move (sweptMap B (d.chart.C ∘ fun t => (H t,f (H t))) Ω d.k)
        (sweptMap B (d.chart.C ∘ Z) ω d.k) ξ := by
  let X := fun t => (H t,f (H t))
  have ai : AnalyticOnNhd ℝ (f ∘ H) univ := fun t _ => (af _ trivial).comp (ah t trivial)
  have ax : AnalyticOnNhd ℝ X univ := fun t _ => (ah t trivial).prod (ai t trivial)
  have mx (t) : X t ∈ band f r := by simp [X,band,pr]
  have rx := center_rotation fl af.continuous pr
    (fun q hq => (ok q hq).2.2.2.1.continuousAt.continuousWithinAt)
  have curve : LiftCurve (lifted d (back B (2*π))) H (f ∘ H) Ω 0 X := by
    refine ⟨ax,fun t => by simp [X,dh,pf (H t)],fun t =>
      le_trans (by norm_num : (1:ℝ)/8 ≤ 1/4) (low t).1,rx,?_⟩
    intro t
    have dx : deriv X t = (deriv (fun s => H s) t,deriv (f ∘ H) t) :=
      ((ah t trivial).differentiableAt.hasDerivAt.prodMk
        (ai t trivial).differentiableAt.hasDerivAt).deriv
    rw [dx]
    simp [X]
  have op := band_open af.continuous r
  have sx := sweep_launch d vac op ok ax mx rx
  have tx := sweep_torus d vac op ok curve mx irr
  obtain ⟨η,pe,dom⟩ := shell_domains h.in_domain h.2.2.2.2.1 tx.2.2.2.2.1 eq cc vac.isOpen cov
  obtain ⟨δ,pd,close⟩ := sweep_close d ax.contDiff sx (fun t => (ok _ (mx t)).2.1) tx (lt_min pe px)
  refine ⟨tx,δ,pd,?_⟩
  intro ω Z u near small l ins tor apart
  have sz := sweep_launch d vac op ok l.1 ins l.2.2.2.1
  suffices m : C1Move (sweptMap B (d.chart.C ∘ X) Ω d.k)
      (sweptMap B (d.chart.C ∘ Z) ω d.k) (min η ξ) from
    ⟨dom tor.2.2.2.2.1 apart (fun q => ⟨(m q).1.trans (min_le_left _ _),(m q).2.trans (min_le_left _ _)⟩),
     fun q => ⟨(m q).1.trans (min_le_right _ _),(m q).2.trans (min_le_right _ _)⟩⟩
  apply close near l.1.contDiff _ sz (fun t => (ok _ (ins t)).2.1) tor
  intro t
  have dx : deriv X t = (deriv (fun s => H s) t,deriv (f ∘ H) t) :=
    ((ah t trivial).differentiableAt.hasDerivAt.prodMk
      (ai t trivial).differentiableAt.hasDerivAt).deriv
  rw [dx]
  exact ⟨((l.2.2.2.2 t).1.trans_lt small),((l.2.2.2.2 t).2.trans_lt small)⟩

theorem central_threshold {f : ℝ → ℝ} {H : ℝ ≃o ℝ} {Ω r a ε : ℝ} {B₀ : Space → Space}
    (h : IrrationalTorus p R z ι) (cc : ConfiningCore B₀ R z a ε)
    (af : AnalyticOnNhd ℝ f univ) (pf : Function.Periodic f (2*π)) (pr : 0 < r)
    (ah : AnalyticOnNhd ℝ (fun t => H t) univ) (dh : ∀ t, H (t+2*π) = H t+2*π)
    (low : ∀ t, deriv (fun u => H u) t ∈ Icc (1/4:ℝ) 3)
    (vac : VacuumField V B) (cov : range (torusMap R z) ⊆ V)
    (ok : ∀ q ∈ band f r, Travels V B (2*π) (d.chart.C q) ∧ Twists d (back B (2*π)) σ c q)
    (eq : sweepRange B (d.chart.C ∘ fun t => (H t,f (H t))) Ω d.k = range (torusMap R z))
    (irr : Irrational (Ω/(2*π))) (fl : PeriodFlanks d V B f H Ω σ r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {ω : ℝ} {Z : ℝ → Plane} {u : ℝ}, |ω-Ω| < δ → u < δ →
      LiftCurve (lifted d (back B (2*π))) H (f ∘ H) ω u Z → (∀ t, Z t ∈ band f r) →
      SweptTorus V B (d.chart.C ∘ Z) ω d.k →
      Disjoint (sweepRange B (d.chart.C ∘ Z) ω d.k) (closure (core R z)) →
      ShellControl d V B (d.chart.C ∘ Z) ω := by
  obtain ⟨_,δ,pδ,get⟩ := fine_threshold d one_pos h cc af pf pr ah dh low vac cov ok eq irr fl
  exact ⟨δ,pδ,fun near small l ins tor apart => (get near small l ins tor apart).1⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
