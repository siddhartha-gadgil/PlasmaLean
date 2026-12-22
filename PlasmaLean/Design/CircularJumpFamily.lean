/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpShifts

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

def JumpFamily (V : Set Space) (B : Space → Space) (L Ω b : ℝ) :=
  ∃ C : ℝ → Plane, SweptTorus V B C Ω d.k ∧ sweepRange B C Ω d.k = range (torusMap R z) ∧
  ∀ ξ : ℝ, 0 < ξ → ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∃ᶠ ω in 𝓝 Ω, ω ≠ Ω ∧ ω/(2*π) ∈ CoilControl.retained γ 3 ∧
    ∃ Z : ℝ → Plane, ShellControl d V B Z ω ∧ SweptTorus V B Z ω d.k ∧
      Disjoint (sweepRange B Z ω d.k) (closure (core R z)) ∧
      C1Move (sweptMap B C Ω d.k) (sweptMap B Z ω d.k) ξ ∧
      let K := sweptMap B Z ω d.k
      (∀ φ, meridional K (L • B) φ = L*(2*π*b)) ∧
      Nonempty (MarkedSeed K (B ∘ K) (d.k-ω/(2*π)) b)

theorem jump_family {f : ℝ → ℝ} {r τ Ω L b : ℝ} {H : ℝ ≃o ℝ}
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
    {η : ℝ} {ρ : Plane → ℝ} (pe : 0 < η) (freq : Ω/(2*π) ∈ CoilControl.retained η 3)
    (pc : 0 < c) (prep : PreparedGraph (band f r) (lifted d (back B (2*π))) ρ H (f ∘ H) Ω)
    (hit : IntersectionData (lifted d (back B (2*π))) H (f ∘ H))
    (inside : ∀ u, d.Z u ∈ F.LaunchDomain)
    (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (graph : range (fun x => d.chart.C (x,f x)) = range d.Z)
    (sub : band f r ⊆ strip d) (base : range (torusMap R z) ⊆ sweepRange B d.Z 0 d.k) : JumpFamily d V B L Ω b := by
  obtain ⟨γ,pg,lg,hi,lo⟩ := three_sides pe freq
  obtain ⟨D,pD,curves⟩ := flanks_at af pf ah dh low sg pc pr
    (fun q hq => (ok q hq).2.2.2.1.differentiableAt)
    (fun q hq => (ok q hq).2.2.2.2) prep hit pg
  have lift {y : ℝ} (m : y ∈ CoilControl.retained γ 3) : y ∈ CoilControl.retained γ 6 :=
    fun j hj k => (div_le_div_of_nonneg_left pg.le (by positivity)
      (pow_le_pow_right₀ (by exact_mod_cast hj : (1:ℝ) ≤ j) (by norm_num : 3 ≤ 6))).trans (m j hj k)
  have full : ∀ᶠ ω : ℝ in 𝓝 Ω, ω ≠ Ω → ω/(2*π) ∈ CoilControl.retained γ 6 →
      ∃ Z, LiftCurve (lifted d (back B (2*π))) H (f ∘ H) ω (D*|ω-Ω|) Z ∧
        (∀ t, Z t ∈ band f r ∧ 0 < σ*(ω-Ω)*((Z t).2-f (Z t).1)) ∧
        SamePeriod B R z (d.chart.C ∘ Z) ω d.k ∧
        SweptTorus V B (d.chart.C ∘ Z) ω d.k ∧
        Disjoint (sweepRange B (d.chart.C ∘ Z) ω d.k) (range (torusMap R z)) := by
    filter_upwards [curves] with ω get
    intro ne hf
    obtain ⟨Z,l,ord⟩ := get ne hf
    obtain ⟨tor,apart⟩ := sweep_one d af.continuous pf graph pr sub vac ok base l ord
      (CoilControl.retained_irrational pg hf)
    exact ⟨Z,l,ord,sweep_period d inside h ak af pf graph pr sub vac cov ok l.1 l.2.1
      (fun t => (ord t).1) tor,tor,apart⟩
  have fl : PeriodFlanks d V B f H Ω σ r :=
    ⟨γ,D,pg,pD,hi.mono (fun _ m => lift m),lo.mono (fun _ m => lift m),full⟩
  have get := fun {ξ : ℝ} (px : 0 < ξ) => fine_threshold d px h cc af pf pr ah dh low vac cov ok eq irr fl
  refine ⟨_,(get one_pos).1,eq,?_⟩
  intro ξ px
  obtain ⟨_,δ,pδ,control⟩ := get px
  have c₁ : Continuous (fun ω : ℝ => |ω-Ω|) := by fun_prop
  have c₂ : Continuous (fun ω : ℝ => D*|ω-Ω|) := by fun_prop
  have sm : ∀ᶠ ω in 𝓝 Ω, |ω-Ω| < δ ∧ D*|ω-Ω| < δ :=
    (c₁.continuousAt.eventually (gt_mem_nhds (by simp [pδ]))).and
      (c₂.continuousAt.eventually (gt_mem_nhds (by simp [pδ])))
  refine ⟨γ,pg,lg,?_⟩
  apply ((exterior_three sg st hi lo).and_eventually (full.and sm)).mono
  rintro ω ⟨⟨sign,freq⟩,go,near,small⟩
  have ne : ω ≠ Ω := by intro e; simp [e] at sign
  obtain ⟨Z,l,ord,per,tor,apart⟩ := go ne (lift freq)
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
