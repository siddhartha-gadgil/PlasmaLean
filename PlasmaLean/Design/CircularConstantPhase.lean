/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularResonant
public import PlasmaLean.Design.CircularElliptic

/-! # Angle-independent cubic coefficients of the normalized magnetic turn -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

/-- A single polynomial chart works for every direction on this ellipse.
The phase coefficient is constant. The second constant measures the
radial component of the cubic residual. -/
def ConstantPhase (g : Flow p (2*π)) (A B τ : ℝ) : Prop :=
  ∃ Q H D ρ, g.Normalizes Q H D ∧ CubicMap H ∧ CubicMap D ∧
    (∀ z, D (monodromy z) = monodromy (D z)) ∧
    ∀ α : ℝ, let z := ellipse A B α
      ellipseDot A B (monodromy z) (D z) = ρ ∧
      pairing z.1 z.2 (D z) = 2*τ ∧
      (∀ᶠ e in 𝓝[≠] (0:ℝ), 0 < ellipseDot A B (prediction Q H z e) (chart Q H (g.turn z e))) ∧
      Tendsto (fun e => g.phase Q H A B α e / e^2) (𝓝[≠] 0) (𝓝 τ)

theorem HasAngularMean.constant {g : Flow p (2*π)} {A B m : ℝ}
    (hm : g.HasAngularMean A B m) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B)
    (hd : A^2-B^2=4*(5/2)/omega) :
    g.ConstantPhase A B (2*m) := by
  obtain ⟨Q,H,D,h,ch,cd,comm⟩ := g.resonant hh hp
  have eq := commute_ellipse A B ha hb D cd.cont comm
  have mean := hm.2 Q H D h cd.cont
  unfold angularMean at mean
  simp_rw [eq] at mean
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at mean
  have val : pairing (ellipseX A 0) (ellipseY B 0) (D (ellipse A B 0)) = 2*(2*m) := by
    rw [← mean]
    field_simp
    ring
  refine ⟨Q,H,D,_,h,ch,cd,comm,fun α =>
    ⟨commute_ellipse_dot A B ha hb D cd.cont comm α,(eq α).trans val,?_⟩⟩
  have e : pairing (ellipse A B α).1 (ellipse A B α).2 (D (ellipse A B α)) / 2 = 2*m := by
    change pairing (ellipseX A α) (ellipseY B α) _ / 2 = _
    rw [eq,val]
    ring
  have ph := h.phase A B ha hb hd α
  dsimp only at ph
  rw [e] at ph
  exact ph

end PlasmaLean.Circular.Construction.Flow

namespace PlasmaLean.Circular.Construction
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter Control
open scoped Topology

/-- The magnetic phase coefficient is nonzero in every direction in one
chart, with the same threshold and strict one-pass maximum as before.
The prescribed scalar on the bounce side is the quartic model integral. -/
theorem constant_phase_construction :
    ∃ θ ∈ Ioo 0 π, ∃ s ∈ Ioo (-θ) θ, ∃ A B τ : ℝ,
    0 < A ∧ 0 < B ∧ (5/2+3)*B/omega=A ∧ (3-5/2)*A/omega=B ∧
    A^2-B^2=4*(5/2)/omega ∧ 300*π/11 ≤ |τ| ∧
    ∃ (p : Poly) (k : ℝ), (k = 0 ∨ k = 1) ∧ ∀ y : ℝ, ∃ b : Program,
      quartic θ s b = y ∧
      let q := p + Control.tail k b
      IsHarmonic q ∧ Seed.Fits q ∧ VacuumField domain (target q) ∧
      (∃ f : Flow q π, (∀ᶠ z in 𝓝[≠] (0:Plane), f.labelAction θ z < f.labelAction θ 0) ∧
        ∀ᶠ z in 𝓝 (0:Plane), ∃ l r, f.Mirrors θ z.1 z.2 1 l r) ∧
      Nonempty (Flow q (2*π)) ∧ ∀ F : Flow q (2*π), F.ConstantPhase A B τ := by
  obtain ⟨θ,ht,s,hs,A,B,m,hA,hB,ha,hb,hd,hm,p,k,hk,sel⟩ := angular_construction
  refine ⟨θ,ht,s,hs,A,B,2*m,hA,hB,ha,hb,hd,?_,p,k,hk,?_⟩
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  intro y
  obtain ⟨b,hy,ih,iq,hv,peak,F,all⟩ := sel y
  exact ⟨b,hy,ih,iq,hv,peak,F,fun g => (all g).constant ih iq ha hb hd⟩

end PlasmaLean.Circular.Construction
