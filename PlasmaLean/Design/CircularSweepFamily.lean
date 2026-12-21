/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSweepOutside

/-! # Exterior tori with a prescribed signed poloidal period -/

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

def OuterFamily (V : Set Space) (B : Space → Space) (L Ω b : ℝ) :=
  ∃ γ : ℝ, 0 < γ ∧ ∃ᶠ ω in 𝓝 Ω, ω ≠ Ω ∧ ω/(2*π) ∈ CoilControl.retained γ 6 ∧
    ∃ Z : ℝ → Plane, SweptTorus V B Z ω d.k ∧
      Disjoint (sweepRange B Z ω d.k) (closure (core R z)) ∧
      let U := suspend (track B) Z (ω/(2*π))
      ∀ φ, meridional (torusMap (fun x t => 1+(U (d.k*t-x) t).1)
        (fun x t => (U (d.k*t-x) t).2)) (L • B) φ = b

theorem scale_meridian (B : Space → Space) (L φ : ℝ) :
    meridional (torusMap R z) (L • B) φ = L * poloidalPeriod B R z φ := by
  unfold meridional poloidalPeriod torusForm
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp [real_inner_smul_left]

theorem outer_family {f : ℝ → ℝ} {r τ Ω L b : ℝ} {H : ℝ ≃o ℝ}
    (h : IrrationalTorus p R z ι) (sg : |σ| = 1) (st : |τ| = 1) (ext : Exterior d f r τ)
    (vac : VacuumField V B)
    (tr : ∀ q ∈ band f r, Travels V B (2*π) (d.chart.C q))
    (mer : meridional (torusMap R z) (L • B) 0 = b)
    (fl : PeriodFlanks d V B f H Ω σ r) : OuterFamily d V B L Ω b := by
  obtain ⟨γ,D,pg,_,hi,lo,get⟩ := fl
  refine ⟨γ,pg,?_⟩
  apply ((exterior_shifts sg st hi lo).and_eventually get).mono
  rintro ω ⟨⟨sign,freq⟩,go⟩
  have ne : ω ≠ Ω := by intro e; simp [e] at sign
  obtain ⟨Z,_,ord,per,tor,apart⟩ := go ne freq
  have side : 0 < τ*((Z 0).2-f (Z 0).1) := by
    have pos := mul_pos sign (ord 0).2
    apply pos_of_mul_pos_left _ (sq_nonneg (σ*(ω-Ω)))
    convert pos using 1
    ring
  have ins (t) := (ord t).1
  refine ⟨ne,freq,d.chart.C ∘ Z,tor,sweep_outside d h ext vac
    (fun t => tr _ (ins t)) ins side tor apart,?_⟩
  intro U φ
  rw [scale_meridian,per φ 0,← scale_meridian,mer]

end Persist

end PlasmaLean.Circular.Construction.Flow
