/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRescaledEnergy
public import PlasmaLean.Design.CircularRescaledPhase
public import PlasmaLean.Theory.Circular.CompactBounds

/-! # Uniform rescaled magnetic return on compact annuli -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} {A B τ : ℝ}

/-- Both polar errors have a common bound including derivatives with respect
to the signed scale. The dot product fixes the local branch of the angle. -/
theorem MagneticTwist.annulus {g : Flow p (2*π)} (h : g.MagneticTwist A B τ)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (hA : 0 < A) (hB : 0 < B)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B) (hd : A^2-B^2=4*(5/2)/omega) :
    ∃ (e : OpenPartialHomeomorph Plane Plane) (R : ℝ × Plane → Plane)
      (P Q : ℝ × Plane → ℝ), (0:Plane) ∈ e.source ∧ e 0 = 0 ∧
      (∀ n : ℕ, ContDiff ℝ n (e : Plane → Plane)) ∧
      HasStrictFDerivAt (e : Plane → Plane) (ContinuousLinearMap.id ℝ Plane) 0 ∧
      AnalyticAt ℝ (e : Plane → Plane) 0 ∧
      ∀ (S : Set Plane), IsCompact S → (∀ z ∈ S, 0 < energy A B z) →
      ∀ n : ℕ, ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ w ∈ Icc (-δ) δ ×ˢ S,
        let Y := scaledImage A B τ R w
        let F := fun u => (R u,P u,Q u)
        (w.1 • w.2 ∈ e.target ∧ g.returnMap (e.symm (w.1 • w.2)) ∈ e.source ∧
          e (g.returnMap (e.symm (w.1 • w.2))) = w.1 • Y ∧
          0 < ellipseDot A B (monodromy w.2) Y ∧
          energy A B Y = energy A B w.2 + w.1^3 * P w ∧
          angle A B (monodromy w.2) Y = w.1^2 * (τ * energy A B w.2) + w.1^3 * Q w) ∧
        ContDiffAt ℝ n F w ∧ ∀ j : ℕ, j ≤ n → ‖iteratedFDeriv ℝ j F w‖ ≤ C := by
  obtain ⟨e,R,src,h0,ce,d,ae,hr,eq⟩ := h.rescaled hh hp hA hB ha hb hd
  obtain ⟨P,cp,ep⟩ := rescaled_energy A B τ ha hb R hr
  obtain ⟨Q,hq⟩ := rescaled_phase A B τ hA hB R hr
  refine ⟨e,R,P,Q,src,h0,ce,d,ae,?_⟩
  intro S hs pos n
  have px (z) (hz : z ∈ S) : 0 < energy A B (monodromy z) := by
    unfold energy; rw [ellipse_invariant A B ha hb]; exact pos z hz
  apply compact_bounds n hs
  · intro z hz
    exact (hr z n).prodMk ((cp z n).prodMk ((hq z (px z hz)).1 n))
  intro z hz
  let D := fun w : ℝ × Plane => ellipseDot A B (monodromy w.2) (scaledImage A B τ R w)
  have cd : ContinuousAt D (0,z) := by
    have cr := (hr z n).continuousAt
    have cm : Continuous monodromy := by unfold monodromy X Y Rotation.u Rotation.v; fun_prop
    unfold D scaledImage energy ellipseDot tangentMap
    fun_prop
  have dp : 0 < D (0,z) := by
    have u := px z hz
    unfold energy at u
    simp [D,scaledImage]
    linarith
  filter_upwards [eq z,(hq z (px z hz)).2,cd.eventually (lt_mem_nhds dp)] with w hw qw dw
  exact ⟨hw.1,hw.2.1,hw.2.2,dw,ep w,qw⟩

end PlasmaLean.Circular.Construction.Flow
