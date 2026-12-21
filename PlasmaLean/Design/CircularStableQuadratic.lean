/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStableConstruction
public import PlasmaLean.Design.CircularBarrier

/-! # A stable magnetic axis and the complete directional quadratic action limits -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter Control
open scoped Topology

/-- All forward turns and intervening arcs are controlled for field lines
launched sufficiently near the circular axis. The programmable quartic
integral is separate from the Birkhoff coefficient of the bounce map. -/
theorem stable_quadratic_construction :
    ∃ θ ∈ Ioo 0 π, ∃ s ∈ Ioo (-θ) θ, ∃ A B τ : ℝ,
    0 < A ∧ 0 < B ∧ (5/2+3)*B/omega=A ∧ (3-5/2)*A/omega=B ∧
    A^2-B^2=4*(5/2)/omega ∧ 300*π/11 ≤ |τ| ∧
    ∃ (p : Poly) (k : ℝ), (k = 0 ∨ k = 1) ∧ ∀ y : ℝ, ∃ b : Program,
      quartic θ s b = y ∧
      let q := p + Control.tail k b
      IsHarmonic q ∧ Seed.Fits q ∧ VacuumField domain (target q) ∧
      (∃ f : Flow q π,
        (∀ x y : ℝ, let u := Control.launch s x y
          Tendsto (fun e : ℝ => (f.labelAction θ (e • u) - f.labelAction θ 0) / e^2)
            (𝓝[≠] 0) (𝓝 (-(x^2+y^2)))) ∧
        (∀ᶠ z in 𝓝[≠] (0:Plane), f.labelAction θ z < f.labelAction θ 0) ∧
        ∀ᶠ z in 𝓝 (0:Plane), ∃ l r, f.Mirrors θ z.1 z.2 1 l r) ∧
      Nonempty (Flow q (2*π)) ∧ ∀ F : Flow q (2*π),
        F.MagneticTwist A B τ ∧ F.RotatingSections τ ∧ F.NestedSections ∧ F.StableAxis := by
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
  obtain ⟨k,m,hk,hm,all⟩ := G.separated ph pp A B ha hb hd a
  have bound : 300*π/11 ≤ |2*m| := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have ne : 2*m ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) bound)
  refine ⟨θ,ht,s,hs,A,B,2*m,hA,hB,ha,hb,hd,bound,p + addition 2 a,k,hk,?_⟩
  intro y
  obtain ⟨_,_,b,_,_,_,hc⟩ := sel D (fun _ => 0) (fun _ _ => 1-y)
  refine ⟨b,by linarith,?_⟩
  obtain ⟨ih,iq,hv⟩ := field_and_seed hh hp a k b
  obtain ⟨f⟩ := flow_exists ih iq pi_pos.le
  obtain ⟨F⟩ := flow_exists ih iq (show 0 ≤ 2*π by positivity)
  have he : p + addition 2 a + Control.tail k b = assemble p a k b := by
    rw [Control.tail,← add_assoc]; rfl
  dsimp only
  rw [he]
  have limits : ∀ x y : ℝ, let u := Control.launch s x y
      Tendsto (fun e => (f.action θ u.1 u.2 e - f.action θ u.1 u.2 0)/e^2)
        (𝓝[≠] 0) (𝓝 (-(x^2+y^2))) := by
    intro x y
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
  refine ⟨ih,iq,hv,⟨f,?_,f.peak θ s (f.stable ih iq ht hz) limits,?_⟩,⟨F⟩,?_⟩
  · intro x y
    simp only [f.labelAction_smul]
    rw [show f.labelAction θ 0 = f.action θ (Control.launch s x y).1 (Control.launch s x y).2 0
      by simpa using f.labelAction_smul θ 0 (Control.launch s x y)]
    exact limits x y
  · filter_upwards [f.launch_mirrors ih iq ht] with z hz'
    obtain ⟨l,r,m,_⟩ := hz'
    exact ⟨l,r,m⟩
  · have mean : ∀ H : Flow (assemble p a k b) (2*π), H.HasAngularMean A B m := by
      rw [← he]
      exact all b
    intro H
    have twist := ((mean H).constant ih iq ha hb hd).twist ih iq hA hB ha hb hd
    have rot := twist.rotating_sections ih iq hA hB ha hb hd ne
    exact ⟨twist,rot,H.nested_of_boundaries rot.invariant,H.stable_of_boundaries ih iq rot.invariant⟩

end PlasmaLean.Circular.Construction
