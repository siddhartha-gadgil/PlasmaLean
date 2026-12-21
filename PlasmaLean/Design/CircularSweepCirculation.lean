/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSweepLoop
public import PlasmaLean.Design.CircularSweepPeriod
public import PlasmaLean.Design.CircularSweepDeform

/-! # Poloidal circulation on the suspended tori -/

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

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space} {σ c ω : ℝ} {S : Set Plane}
  {Y : ℝ → Plane} (d : SectionWitness F R z ι)

theorem period_const (vac : VacuumField V B)
    {B' : Space → Space} (tor : FieldTorus B' R z ι) (an : AnalyticOnNhd ℝ (torusMap R z) univ)
    (mem : range (torusMap R z) ⊆ V) (φ : ℝ) :
    poloidalPeriod B R z φ = poloidalPeriod B R z 0 := by
  have sl : ContDiff ℝ 2 (slice R z) := (slice_analytic an).contDiff
  have cx : ContDiff ℝ 2 (fun p : Plane => R p.1 p.2) := by
    simpa [slice] using sl.fst.add (contDiff_const (c := (1:ℝ)))
  exact (tor.periodicC2Torus cx sl.snd).poloidalPeriod_eq_of_curl_eq_zero vac.isOpen
    (vac.contDiffOn.of_le (by norm_num)) vac.curl_eq_zero (fun q => mem (mem_range_self q)) φ 0

def SamePeriod (B : Space → Space) (R z : ℝ → ℝ → ℝ) (Z : ℝ → Plane) (ω : ℝ) (k : ℤ) :=
  let U := suspend (track B) Z (ω/(2*π))
  ∀ φ ψ, poloidalPeriod B (fun x t => 1+(U (k*t-x) t).1)
    (fun x t => (U (k*t-x) t).2) φ = poloidalPeriod B R z ψ

theorem sweep_period {f : ℝ → ℝ} {r : ℝ} (inside : ∀ t, d.Z t ∈ F.LaunchDomain)
    (h : IrrationalTorus p R z ι) (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (af : AnalyticOnNhd ℝ f univ) (pf : Function.Periodic f (2*π))
    (eq : range (fun x => d.chart.C (x,f x)) = range d.Z)
    (pr : 0 < r) (sub : band f r ⊆ strip d)
    (vac : VacuumField V B) (cov : range (torusMap R z) ⊆ V)
    (ok : ∀ q ∈ band f r, Travels V B (2*π) (d.chart.C q) ∧ Twists d (back B (2*π)) σ c q)
    (ay : AnalyticOnNhd ℝ Y univ) (dy : ∀ t, Y (t+2*π) = Y t + ((2*π,0):Plane))
    (my : ∀ t, Y t ∈ band f r)
    (tor : SweptTorus V B (d.chart.C ∘ Y) ω d.k) :
    SamePeriod B R z (d.chart.C ∘ Y) ω d.k := by
  obtain ⟨X,ax,dx,mx,ex⟩ := base_curve d pf eq pr sub
  obtain ⟨H,ch,deg,mem,h0,h1⟩ := deform_graph af pf ax ay dx dy mx my
  have circ := loop_deform d vac ok ch deg mem
  simp only [h1,h0,ex] at circ
  obtain ⟨_,field,_,_,_,an,im⟩ := tor
  have tr (t) : Travels V B (2*π) ((d.chart.C ∘ Y) t) := (ok _ (my t)).1
  have ft := field 1 one_pos
  rw [one_smul] at ft
  intro φ ψ
  rw [period_const vac ft an im φ,period_zero B an (swept_zero vac tr ω d.k),
    period_const vac (h.2.1 1 one_pos) ak cov ψ,period_zero B ak (central_zero d inside)]
  exact circ

end Persist

end PlasmaLean.Circular.Construction.Flow
