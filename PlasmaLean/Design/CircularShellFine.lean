/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShellMarked

/-! # A straight potential and arbitrarily fine shell for every sufficiently close exterior torus -/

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

def MarkedFamily (V : Set Space) (B : Space → Space) (L Ω b : ℝ) :=
  ∃ C : ℝ → Plane, SweptTorus V B C Ω d.k ∧ sweepRange B C Ω d.k = range (torusMap R z) ∧
  ∀ ξ : ℝ, 0 < ξ → ∃ γ : ℝ, 0 < γ ∧ ∃ᶠ ω in 𝓝 Ω, ω ≠ Ω ∧ ω/(2*π) ∈ CoilControl.retained γ 6 ∧
    ∃ Z : ℝ → Plane, ShellControl d V B Z ω ∧ SweptTorus V B Z ω d.k ∧
      Disjoint (sweepRange B Z ω d.k) (closure (core R z)) ∧
      C1Move (sweptMap B C Ω d.k) (sweptMap B Z ω d.k) ξ ∧
      let K := sweptMap B Z ω d.k
      (∀ φ, meridional K (L • B) φ = L*(2*π*b)) ∧
      Nonempty (MarkedSeed K (B ∘ K) (d.k-ω/(2*π)) b)

theorem marked_family {f : ℝ → ℝ} {r τ Ω L b : ℝ} {H : ℝ ≃o ℝ}
    (h : IrrationalTorus p R z ι) (sg : |σ| = 1) (st : |τ| = 1) (ext : Exterior d f r τ)
    (vac : VacuumField V B)
    {a ε : ℝ} {B₀ : Space → Space}
    (cc : ConfiningCore B₀ R z a ε)
    (af : AnalyticOnNhd ℝ f univ) (pf : Function.Periodic f (2*π)) (pr : 0 < r)
    (ah : AnalyticOnNhd ℝ (fun t => H t) univ) (dh : ∀ t, H (t+2*π) = H t+2*π)
    (low : ∀ t, deriv (fun u => H u) t ∈ Icc (1/4:ℝ) 3)
    (cov : range (torusMap R z) ⊆ V)
    (ok : ∀ q ∈ band f r, Travels V B (2*π) (d.chart.C q) ∧ Twists d (back B (2*π)) σ c q)
    (eq : sweepRange B (d.chart.C ∘ fun t => (H t,f (H t))) Ω d.k = range (torusMap R z))
    (irr : Irrational (Ω/(2*π)))
    (pl : 0 < L) (mer : meridional (torusMap R z) (L • B) 0 = L*(2*π*b))
    (fl : PeriodFlanks d V B f H Ω σ r) : MarkedFamily d V B L Ω b := by
  have get := fun {ξ : ℝ} (px : 0 < ξ) => fine_threshold d px h cc af pf pr ah dh low vac cov ok eq irr fl
  refine ⟨_,(get one_pos).1,eq,?_⟩
  intro ξ px
  obtain ⟨_,δ,pδ,control⟩ := get px
  obtain ⟨γ,D,pg,_,hi,lo,get⟩ := fl
  have c₁ : Continuous (fun ω : ℝ => |ω-Ω|) := by fun_prop
  have c₂ : Continuous (fun ω : ℝ => D*|ω-Ω|) := by fun_prop
  have sm : ∀ᶠ ω in 𝓝 Ω, |ω-Ω| < δ ∧ D*|ω-Ω| < δ :=
    (c₁.continuousAt.eventually (gt_mem_nhds (by simp [pδ]))).and
      (c₂.continuousAt.eventually (gt_mem_nhds (by simp [pδ])))
  refine ⟨γ,pg,?_⟩
  apply ((exterior_shifts sg st hi lo).and_eventually (get.and sm)).mono
  rintro ω ⟨⟨sign,freq⟩,go,near,small⟩
  have ne : ω ≠ Ω := by intro e; simp [e] at sign
  obtain ⟨Z,l,ord,per,tor,apart⟩ := go ne freq
  have side : 0 < τ*((Z 0).2-f (Z 0).1) := by
    have pos := mul_pos sign (ord 0).2
    apply pos_of_mul_pos_left _ (sq_nonneg (σ*(ω-Ω)))
    convert pos using 1
    ring
  have ins (t) := (ord t).1
  have out := sweep_outside d h ext vac (fun t => (ok _ (ins t)).1) ins side tor apart
  obtain ⟨sh,move⟩ := control near small l ins tor out
  have m (φ) : meridional (torusMap (sweepR B (d.chart.C ∘ Z) ω d.k)
      (sweepZ B (d.chart.C ∘ Z) ω d.k)) (L • B) φ = L*(2*π*b) := by
    rw [scale_meridian]
    exact (congrArg (L * ·) (per φ 0)).trans (by rwa [← scale_meridian])
  exact ⟨ne,freq,d.chart.C ∘ Z,sh,tor,out,move,m,
    tor.marked vac (fun t => (ok _ (ins t)).1) pl (m 0)⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
