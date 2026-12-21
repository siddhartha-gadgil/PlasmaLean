/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistPhase
public import PlasmaLean.Design.CircularPersistDistortion

/-! # Analytic profile and uniqueness of the section graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract
open scoped RealInnerProductSpace

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}

theorem profile (d : SectionWitness F R z ι) {f : ℝ → ℝ} {ρ : ℝ} (pr : 0 < ρ)
    (pf : Function.Periodic f (2*π)) (eq : range (fun u => d.chart.C (u,f u)) = range d.Z)
    (ins : band f ρ ⊆ strip d) :
    AnalyticOnNhd ℝ f univ ∧ ∀ y ∈ strip d, d.chart.C y ∈ range d.Z → y.2 = f y.1 := by
  have unique (y : Plane) (hy : y ∈ strip d) (m : d.chart.C y ∈ range d.Z) :
      y.2 = f y.1 := by
    rw [← eq] at m
    obtain ⟨u,hu⟩ := m
    have mem : (u,f u) ∈ band f ρ := by simpa [band] using pr
    obtain ⟨k,deck⟩ := chart_deck d hy (ins mem) hu.symm
    rw [deck]
    simpa using (pf.zsmul k u).symm
  refine ⟨?_,unique⟩
  obtain ⟨τ,s,r,E,g,α,inside,_,phase,an⟩ := phased d
  have e : f = fun x => (g.X (g.H.symm x)).2 := by
    funext x
    have a := unique _ (inside (g.H.symm x)) ⟨_,(phase _).symm⟩
    change (g.X (g.H.symm x)).2 = f (g.H (g.H.symm x)) at a
    rw [g.H.apply_symm_apply] at a
    exact a.symm
  rw [e]
  intro x hx
  exact analyticAt_snd.comp ((an _ (mem_univ _)).comp (analytic_lift g an x hx))

end PlasmaLean.Circular.Construction.Flow.Persist
