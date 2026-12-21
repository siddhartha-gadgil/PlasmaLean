/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularTransfer
public import PlasmaLean.Design.CircularDriven
public import PlasmaLean.Theory.Circular.ForcedDifference
public import PlasmaLean.Theory.Circular.Launch

/-! # From the change of the field at fixed positions to the change of action -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p q : Poly} {θ x y : ℝ} {j : ℕ}

/-- Transfer a velocity input on the reference ray to a uniform orbit difference. -/
theorem ray_difference {T : ℝ} (g : Flow p T) (f : Flow q T)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (ih : IsHarmonic q) (iq : Seed.Fits q)
    (hj : 0 < j) {P Q W Z : ℝ → ℝ}
    (d : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-T) T,
      ‖(e^j)⁻¹ • (speed q t (g.ray x y e t) - speed p t (g.ray x y e t)) -
        physicalDriven P Q t‖ < δ)
    (h : ∀ t, Driven W Z P Q t) (hw : W 0 = 0) (hz : Z 0 = 0) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-T) T,
      ‖(e^j)⁻¹ • (f.ray x y e t - g.ray x y e t) - physicalDriven W Z t‖ < δ := by
  obtain ⟨r,K,hr,reg⟩ := velocity_tube ih iq T
  have init : physicalDriven W Z 0 = 0 := by simp [physicalDriven,hw,hz]
  have lim : Tendsto (fun e : ℝ => e • (x,y)) (𝓝[≠] 0) (𝓝 (0 : Plane)) := by
    have c : Continuous (fun e : ℝ => e • (x,y)) := by fun_prop
    simpa only [zero_smul] using (c.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  exact SecondFlow.forced_difference (f := speed q) (g := speed p)
    (X := f.ray x y) (Y := g.ray x y) j hj hr K.coe_nonneg f.smooth
    (fun t ht _ hu _ hv => (reg t ht).1.norm_sub_le hu hv)
    ((lim.eventually f.solution).and (lim.eventually g.solution) |>.mono fun e he =>
      ⟨he.1.1.trans he.2.1.symm,fun t ht => ⟨(he.1.2 t ht).1,(he.2.2 t ht).1⟩⟩)
    (g.small_pair f hh hp ih iq x y) init (fun t _ => physical_driven ih iq t (h t)) d

theorem from_direct (g : Flow p π) (f : Flow q π)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (ih : IsHarmonic q) (iq : Seed.Fits q)
    (ht : θ ∈ Ioo 0 π) (hj : 0 < j) {P Q W Z : ℝ → ℝ}
    (d : Direct g q x y j (physicalDriven P Q))
    (h : ∀ t, Driven W Z P Q t) (hw : W 0 = 0) (hz : Z 0 = 0) :
    Tendsto (fun e => (f.action θ x y e - g.action θ x y e) / e^j) (𝓝[≠] 0)
      (𝓝 (∫ t in -θ..θ, weight 2 θ t * W t)) := by
  have cv : ContinuousOn (physicalDriven W Z) (Icc (-π) π) :=
    fun t _ => (physical_driven ih iq t (h t)).continuousAt.continuousWithinAt
  have diff := g.ray_difference f hh hp ih iq hj d.force h hw hz
  obtain ⟨a,b⟩ := g.transfer f hh hp ih iq d cv diff θ
  exact g.action_leading f hh hp ih iq ht hj
    (fun t _ => (h t).1.continuousAt.continuousWithinAt) a b

def source (a : Program) (s x y : ℝ) : ℝ → Plane :=
  physicalDriven (fun t => (normalizedForce a s x y t).1)
    (fun t => (normalizedForce a s x y t).2)

/-- At the cancellation angle the leading action difference is exactly
the control form. The hypothesis compares the fields along the old ray
and does not assume any asymptotic formula for the perturbed orbit. -/
theorem quadratic_of_direct (g : Flow p π) (f : Flow q π)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (ih : IsHarmonic q) (iq : Seed.Fits q)
    (ht : θ ∈ Ioo 0 π) (hz : response 3 (5/2) omega 2 θ 1 0 = 0)
    (s x y : ℝ) (a : Program)
    (d : Direct g q (Control.launch s x y).1 (Control.launch s x y).2 2 (source a s x y)) :
    let u := Control.launch s x y
    Tendsto (fun e => (f.action θ u.1 u.2 e - g.action θ u.1 u.2 e) / e^2) (𝓝[≠] 0)
      (𝓝 (form (quadratic θ s a) x y)) := by
  obtain ⟨W,Z,hw,hz',h,he⟩ := quadratic_realized ht hz s x y a
  rw [he]
  exact g.from_direct f hh hp ih iq ht (by norm_num : 0 < (2:ℕ)) d h hw hz'

end PlasmaLean.Circular.Construction.Flow
