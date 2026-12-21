/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMagneticJet
public import PlasmaLean.Design.CircularMaximum

/-! # A family with a common action maximum and a tunable magnetic return -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p q : Poly}

/-- Average the paired cubic difference of the actual returns on the launch ellipse.
We establish pointwise convergence before using this quantity. -/
def Flow.moment (g : Flow p (2*π)) (f : Flow q (2*π)) (A B : ℝ) :=
  (∫ α in (0:ℝ)..2*π, limUnder (𝓝[≠] (0:ℝ))
    (g.change f (ellipseX A α) (ellipseY B α))) / (4*(2*π))

theorem Flow.return_moment (g : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (k : ℝ) (b : Program) (f : Flow (p + Control.tail k b) (2*π)) (A B : ℝ)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B)
    (hd : A^2-B^2=4*(5/2)/omega) :
    g.moment f A B = k * magneticSlope (5/2) omega := by
  unfold moment
  simp_rw [(g.magnetic_change hh hp k b f _ _).limUnder_eq]
  rw [intervalIntegral.integral_const_mul,magnetic_average A B ha hb hd]
  field_simp

/-- The same seed with a fixed cubic control works for every pair of higher
controls. The radius of the action maximum may depend on those controls. -/
theorem magnetic_family :
    ∃ θ ∈ Ioo 0 π, ∃ s ∈ Ioo (-θ) θ, Function.Surjective (quartic θ s) ∧ ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    ∃ p : Poly, IsHarmonic p ∧ Seed.Fits p ∧ ∃ g : Flow p (2*π),
    ∀ (k : ℝ) (b : Program), let q := p + Control.tail k b
    IsHarmonic q ∧ Seed.Fits q ∧ VacuumField domain (target q) ∧
    (∃ f : Flow q π, (∀ᶠ z in 𝓝[≠] (0:Plane), f.labelAction θ z < f.labelAction θ 0) ∧
      ∀ᶠ z in 𝓝 (0:Plane), ∃ l r, f.Mirrors θ z.1 z.2 1 l r) ∧
    ∃ F : Flow q (2*π), g.moment F A B = k * magneticSlope (5/2) omega := by
  obtain ⟨θ,ht,s,hs,hz,_,sel⟩ := select_programs
  obtain ⟨A,B,hA,hB,ha,hb,hd⟩ := magnetic_axes
  obtain ⟨p,hh,hp⟩ := Seed.seed
  obtain ⟨g⟩ := flow_exists hh hp pi_pos.le
  obtain ⟨Q,hq,lim⟩ := g.quadratic_seed hh hp ht hz
  obtain ⟨D,hD⟩ := pullback hq s
  obtain ⟨a,_,_,eq,_⟩ := sel D (fun _ => 0) (fun _ _ => 0)
  have ph := harmonic_add hh (addition_jets 2 a 0).1
  have pp := preserve hp (high_addition 2 le_rfl a)
  obtain ⟨G⟩ := flow_exists ph pp (show 0 ≤ 2*π by positivity)
  have onto : Function.Surjective (quartic θ s) := by
    intro y
    obtain ⟨_,_,c,_,_,_,hc⟩ := sel D (fun _ => 0) (fun _ _ => 1-y)
    exact ⟨c,by linarith⟩
  refine ⟨θ,ht,s,hs,onto,A,B,hA,hB,_,ph,pp,G,?_⟩
  intro k b
  obtain ⟨ih,iq,hv⟩ := field_and_seed hh hp a k b
  obtain ⟨f⟩ := flow_exists ih iq pi_pos.le
  obtain ⟨F⟩ := flow_exists ih iq (show 0 ≤ 2*π by positivity)
  have he : p + addition 2 a + Control.tail k b = assemble p a k b := by
    rw [Control.tail,← add_assoc]; rfl
  dsimp only
  rw [he]
  refine ⟨ih,iq,hv,⟨f,f.peak θ s (f.stable ih iq ht hz) ?_,?_⟩,F,?_⟩
  · intro x y
    let u := Control.launch s x y
    have sum : form (quadratic θ s a) x y + Q u = -(x^2+y^2) := by
      rw [hD x y]
      calc
        _ = form (D + quadratic θ s a) x y := by simp [form]; ring
        _ = _ := by rw [eq]; simp [form]; ring
    rw [← sum]
    apply ((g.quadratic_change hh hp ht hz a k b f s x y).add (lim u)).congr'
    filter_upwards with e
    rw [g.same_axis f hp iq θ u.1 u.2]
    unfold u
    ring
  · filter_upwards [f.launch_mirrors ih iq ht] with z hz'
    obtain ⟨l,r,m,_⟩ := hz'
    exact ⟨l,r,m⟩
  · revert F
    rw [← he]
    exact fun F => G.return_moment ph pp k b F A B ha hb hd

end PlasmaLean.Circular.Construction
