/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMetricDomain
public import PlasmaLean.Design.CircularMetricMargin
public import PlasmaLean.Design.CircularMetricComplex
public import PlasmaLean.Design.CircularMetricUniform
public import PlasmaLean.Design.CircularMetricTrace

/-! # Compatibility of the positive branch on the Newton neighbourhood -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Metric
namespace MetricData

def Margin (g : MetricData) (p : Label) (R r : ℝ) :=
  ∀ t : ℝ, 0 ≤ t → ∀ (z : ℝ × ℝ) (v : State5),
    |v.1.re-z.1| ≤ R → ‖v.2.2.1-1‖ ≤ R → ‖v.2.2.2.2-(p z : ℂ)‖ ≤ R →
    ((v.1.re,z.2),(Setup.momentum v).re) ∈ g.safe t r

structure FitsSetup {d : Plan} (g : MetricData) (u : Setup d) (p : Label) : Prop where
  branch : ∃ f : ComplexMetric, f.Extends g ∧ u.H = f.H ∧ u.V = f.V
  label : ∀ t : ℝ, (t:ℂ) ∈ ball (0:ℂ) d.ρ → slice (u.seed t).X = Prod.fst
  seed : ∀ t : ℝ, (t:ℂ) ∈ ball (0:ℂ) d.ρ → ∀ z,
    ((u.seed t).state (embedPoint z)).2.2.2.2 = (p z : ℂ)

theorem setup_compatible {d : Plan} {g : MetricData} {p : Label} {u : Setup d}
    {t r R m M : ℝ} (matchSeed : g.FitsSetup u p) (hr : 0 < r)
    (small : d.r/2 ≤ R) (safe : g.Margin p R r)
    (pt : 0 ≤ t) (ht : (t:ℂ) ∈ ball (0:ℂ) d.ρ)
    {U : Domain (g.H t) (g.V t) m M} (eq : U.S = g.safe t r) :
    u.Compatible t U := by
  intro z v near0 a _ c _ e
  change dist v ((u.seed t).state (embedPoint z)) ≤ d.r/2 at near0
  have near := near0.trans small
  simp only [Prod.dist_eq,max_le_iff] at near
  have ps : 0 < d.s := by linarith [d.run.init,d.run.pos 0,d.run.room 0]
  have hz : embedPoint z ∈ strip d.s := by simp [embedPoint,strip,ps]
  have j := near.2.2.1
  have w := near.2.2.2.2
  rw [u.J _ ht _ hz,dist_eq_norm] at j
  rw [matchSeed.seed t ht z,dist_eq_norm] at w
  have x : |v.1.re-z.1| ≤ R := by
    have lab : ((u.seed t).state (embedPoint z)).1.re = z.1 :=
      congrFun (matchSeed.label t ht) z
    have b := near.1
    rw [dist_eq_norm] at b
    simpa only [Complex.sub_re,lab] using (Complex.abs_re_le_norm _).trans b
  have inside := safe t pt z v x j w
  have hd : 0 < g.disc t (v.1.re,z.2) (Setup.momentum v).re :=
    lt_of_lt_of_le (by positivity : 0 < r^2) inside
  have hp : (Setup.momentum v).im = 0 := by simp [Setup.momentum,Complex.div_im,c,e]
  obtain ⟨f,h,eqH,eqV⟩ := matchSeed.branch
  refine ⟨eq.symm ▸ inside,?_⟩
  simpa only [Setup.momentum,eqH,eqV] using f.restrict h t z v.1 (Setup.momentum v) a hp hd

structure Matches {d : Settings} (g : MetricData) (u : Seed d) (p : Label) : Prop where
  branch : ∃ f : ComplexMetric, f.Extends g ∧ u.H = f.H ∧ u.V = f.V
  seed : ∀ t : ℝ, (t:ℂ) ∈ ball (0:ℂ) d.ρ → ∀ z,
    ((u.seed t).state (embedPoint z)).2.2.2.2 = (p z : ℂ)

theorem compatible {d : Settings} {g : MetricData} {p : Label} {u : Seed d}
    {t r R m M : ℝ} (matchSeed : g.Matches u p) (hr : 0 < r)
    (small : d.r/2 ≤ R) (safe : g.Margin p R r)
    (pt : 0 ≤ t) (ht : (t:ℂ) ∈ ball (0:ℂ) d.ρ)
    {U : Domain (g.H t) (g.V t) m M} (eq : U.S = g.safe t r) :
    u.setup.Compatible t U := by
  exact setup_compatible (u := u.setup) (p := p)
    ⟨matchSeed.branch,u.label,matchSeed.seed⟩ hr small safe pt ht eq

end MetricData

end PlasmaLean.Circular.CoilControl.Newton
