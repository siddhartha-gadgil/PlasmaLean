/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSweepSeparate

/-! # Disjoint invariant surfaces for each fixed pressure field -/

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

def SweptFlanks (V : Set Space) (B : Space → Space) (f : ℝ → ℝ) (H : ℝ ≃o ℝ)
    (Ω σ r : ℝ) :=
  ∃ γ D : ℝ, 0 < γ ∧ 0 < D ∧
    (∃ᶠ ω in 𝓝[>] Ω, ω/(2*π) ∈ CoilControl.retained γ 6) ∧
    (∃ᶠ ω in 𝓝[<] Ω, ω/(2*π) ∈ CoilControl.retained γ 6) ∧
    ∀ᶠ ω : ℝ in 𝓝 Ω, ω ≠ Ω → ω/(2*π) ∈ CoilControl.retained γ 6 →
      ∃ Z, LiftCurve (lifted d (back B (2*π))) H (f ∘ H) ω (D*|ω-Ω|) Z ∧
        (∀ t, Z t ∈ band f r ∧ 0 < σ*(ω-Ω)*((Z t).2-f (Z t).1)) ∧
        SweptTorus V B (d.chart.C ∘ Z) ω d.k ∧
        Disjoint (sweepRange B (d.chart.C ∘ Z) ω d.k) (range (torusMap R z))

theorem sweep_one {f : ℝ → ℝ} {r Ω : ℝ} {H : ℝ ≃o ℝ}
    (cf : Continuous f) (pf : Function.Periodic f (2*π))
    (eq : range (fun x => d.chart.C (x,f x)) = range d.Z)
    (pr : 0 < r) (sub : band f r ⊆ strip d)
    (vac : VacuumField V B)
    (ok : ∀ q ∈ band f r, Travels V B (2*π) (d.chart.C q) ∧ Twists d (back B (2*π)) σ c q)
    (base : range (torusMap R z) ⊆ sweepRange B d.Z 0 d.k)
    {a : ℝ} {Z : ℝ → Plane}
    (l : LiftCurve (lifted d (back B (2*π))) H (f ∘ H) ω a Z)
    (ord : ∀ t, Z t ∈ band f r ∧ 0 < σ*(ω-Ω)*((Z t).2-f (Z t).1))
    (irr : Irrational (ω/(2*π))) :
    SweptTorus V B (d.chart.C ∘ Z) ω d.k ∧
      Disjoint (sweepRange B (d.chart.C ∘ Z) ω d.k) (range (torusMap R z)) := by
  have ins (t) := (ord t).1
  have off (t) : (Z t).2 ≠ f (Z t).1 := by
    intro e
    have k := (ord t).2
    rw [e,sub_self,mul_zero] at k
    exact lt_irrefl _ k
  have apart := separate_launch d pf eq pr sub ins off
  have reg (t) : Travels V B (2*π) (d.Z t) ∧ 0 < 1+(d.Z t).1 := by
    obtain ⟨u,hu⟩ := eq.symm.subset (mem_range_self t)
    rw [← hu]
    have mem : (u,f u) ∈ band f r := by simpa [band] using pr
    exact ⟨(ok _ mem).1,chart_positive d (sub mem)⟩
  have tr (t) : Travels V B (2*π) ((d.chart.C ∘ Z) t) := (ok _ (ins t)).1
  refine ⟨sweep_torus d vac (band_open cf r) ok l ins
    irr,?_⟩
  apply Disjoint.mono_right base
  exact sweep_apart vac tr (fun t => (reg t).1) apart d.k
    (sweep_properties vac tr (fun t => chart_positive d (sub (ins t)))).1
    (sweep_properties vac (fun t => (reg t).1) (fun t => (reg t).2)).1


theorem sweep_flanks {f : ℝ → ℝ} {r Ω : ℝ} {H : ℝ ≃o ℝ}
    (cf : Continuous f) (pf : Function.Periodic f (2*π))
    (eq : range (fun x => d.chart.C (x,f x)) = range d.Z)
    (pr : 0 < r) (sub : band f r ⊆ strip d)
    (vac : VacuumField V B)
    (ok : ∀ q ∈ band f r, Travels V B (2*π) (d.chart.C q) ∧ Twists d (back B (2*π)) σ c q)
    (base : range (torusMap R z) ⊆ sweepRange B d.Z 0 d.k)
    (curves : Flanks (lifted d (back B (2*π))) f H Ω σ r) :
    SweptFlanks d V B f H Ω σ r := by
  obtain ⟨γ,D,pg,pd,right,left,get⟩ := curves
  refine ⟨γ,D,pg,pd,right,left,?_⟩
  filter_upwards [get] with ω h
  intro ne freq
  obtain ⟨Z,l,ord⟩ := h ne freq
  exact ⟨Z,l,ord,sweep_one d cf pf eq pr sub vac ok base l ord
    (CoilControl.retained_irrational pg freq)⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
