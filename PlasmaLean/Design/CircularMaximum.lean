/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularVarying

/-! # A strict local maximum of the one-pass action for a circular vacuum field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} {θ : ℝ}

/-- The accessible bracket and the action formula persist in a common
neighbourhood of the axis in the original two-dimensional launch plane. -/
theorem Flow.launch_mirrors (g : Flow p π) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (ht : θ ∈ Ioo 0 π) :
    ∀ᶠ z in 𝓝 (0:Plane), ∃ a b, g.Mirrors θ z.1 z.2 1 a b ∧
      g.labelAction θ z = ∫ t in a..b, g.length z.1 z.2 1 t * √(2-cos θ-g.strength z.1 z.2 1 t) := by
  have c (δ : ℝ) (hd : 0 < δ) :
      ∀ᶠ z in 𝓝 (0:Plane), ∀ t ∈ Icc (-π) π,
        |g.strength z.1 z.2 1 t - (2-cos t)| < δ ∧
        ∃ d, HasDerivAt (g.strength z.1 z.2 1) d t ∧ |d - sin t| < δ := by
    filter_upwards [g.near_launch hh hp δ hd] with z he
    rw [show g.strength z.1 z.2 1 = fun t => ‖Flow.field p (t,g.u z t)‖ by
      funext t; simp [Flow.strength,Flow.ray]]
    exact he
  filter_upwards [simple_well_persistence (S := fun z : Plane => g.strength z.1 z.2 1) ht c]
    with z he
  obtain ⟨a,b,h⟩ := he
  refine ⟨a,b,h,Flow.restrict_window h.1.le h.2.2.2.1.le (h.2.1.trans h.2.2.1).le ?_⟩
  intro t hm hn
  have hle := le_of_not_gt (mt (h.2.2.2.2.2.2.2.2.1 t hm).mp hn)
  simp only [sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hle),mul_zero]

/-- One common radius in physical launch coordinates. Fields are actual
harmonic vacuum targets. The two twist selection equations are still
integral-model equations. -/
theorem maximum_action :
    ∃ θ ∈ Ioo 0 π, ∃ s ∈ Ioo (-θ) θ,
      Function.Bijective (fun z : Plane => Control.launch s z.1 z.2) ∧
      ∀ (p : Poly), IsHarmonic p → Seed.Fits p →
      ∀ (mag : Program → ℝ) (bounce : Program → ℝ → ℝ),
      ∃ (a : Program) (k : ℝ) (b : Program),
      let q := assemble p a k b
      IsHarmonic q ∧ Seed.Fits q ∧ VacuumField domain (target q) ∧
      (k = 0 ∨ k = 1) ∧ mag a + k * magneticSlope (5/2) omega ≠ 0 ∧
      bounce a k + quartic θ s b = 1 ∧
      ∃ f : Flow q π,
      (∀ x y : ℝ, let u := Control.launch s x y
        Tendsto (fun e => (f.labelAction θ (e • u) - f.labelAction θ 0) / e^2)
          (𝓝[≠] 0) (𝓝 (-(x^2+y^2)))) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ z : Plane, ‖z‖ < r →
        (z ≠ 0 → f.labelAction θ z < f.labelAction θ 0) ∧
        f.u z 0 = z ∧
        (∀ t ∈ Icc (-π) π, HasDerivAt (f.u z) (speed q t (f.u z t)) t ∧
          0 < 1+(f.u z t).1 ∧ 1/2 < angular t (target q (position t (f.u z t).1 (f.u z t).2))) ∧
        ∃ l r', f.Mirrors θ z.1 z.2 1 l r' ∧
          f.labelAction θ z = ∫ t in l..r', f.length z.1 z.2 1 t * √(2-cos θ-f.strength z.1 z.2 1 t) := by
  obtain ⟨θ,ht,s,hs,hz,bij,sel⟩ := negative_action
  refine ⟨θ,ht,s,hs,bij,?_⟩
  intro p hh hp mag bounce
  obtain ⟨a,k,b,ih,iq,hv,hk,hm,hb,f,hd⟩ := sel p hh hp mag bounce
  have peak := f.peak θ s (f.stable ih iq ht hz) (fun x y => (hd x y).2.1)
  obtain ⟨r,hr,ball⟩ := Metric.eventually_nhds_iff.mp
    ((eventually_nhdsWithin_iff.mp peak).and (f.solution.and (f.launch_mirrors ih iq ht)))
  refine ⟨a,k,b,ih,iq,hv,hk,hm,hb,f,?_,r,hr,?_⟩
  · intro x y
    simp only [f.labelAction_smul]
    rw [show f.labelAction θ 0 = f.action θ (Control.launch s x y).1 (Control.launch s x y).2 0
      by simpa using f.labelAction_smul θ 0 (Control.launch s x y)]
    exact (hd x y).2.1
  · intro z hz'
    obtain ⟨h,⟨u,v⟩,m⟩ := ball (y := z) (by simpa using hz')
    exact ⟨h,u,v,m⟩

end PlasmaLean.Circular.Construction
