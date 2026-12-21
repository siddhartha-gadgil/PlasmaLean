/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTwistStrip
public import PlasmaLean.Theory.Circular.SmallFamily

/-! # Arbitrarily small perturbations in the small-twist scaling -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} {A B τ : ℝ}

/-- Bounds on a fundamental rectangle. The angular displacement and
action displacement of the lifted map are periodic on the whole strip. -/
def SmallError (n : ℕ) (ε l u : ℝ) (E : Plane → Plane) : Prop :=
  (∀ x : Plane, E (x.1+2*π,x.2) = E x) ∧
  ∀ x ∈ Icc 0 (2*π) ×ˢ Icc l u, ContDiffAt ℝ n E x ∧
      ∀ j : ℕ, j ≤ n → ‖iteratedFDeriv ℝ j E x‖ < ε

theorem MagneticTwist.small_twist {g : Flow p (2*π)} (h : g.MagneticTwist A B τ)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (hA : 0 < A) (hB : 0 < B)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B) (hd : A^2-B^2=4*(5/2)/omega)
    {l : ℝ} (hl : 0 < l) (u : ℝ) :
    ∃ (e : OpenPartialHomeomorph Plane Plane) (E : ℝ → Plane → Plane),
      (0:Plane) ∈ e.source ∧ e 0 = 0 ∧
      ∀ (n : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ s : ℝ in 𝓝[≠] 0,
        SmallError n ε l u (E s) ∧
        g.Represents e A B s l u (twistStep τ s (E s)) ∧
        MeetsGraphs l u (twistStep τ s (E s)) := by
  obtain ⟨e,D,src,h0,per,cd,step⟩ := h.strip hh hp hA hB ha hb hd hl u
  refine ⟨e,fun s z => s • D (s,z),src,h0,?_⟩
  intro n ε he
  have sm := small_family (f := D) (S := Icc 0 (2*π) ×ˢ Icc l u) n
    (isCompact_Icc.prod isCompact_Icc) (fun x hx => cd n x hx.2) ε he
  filter_upwards [step,sm.filter_mono nhdsWithin_le_nhds] with s hs hc
  exact ⟨⟨fun x => congrArg (s • ·) (per s x),hc⟩,hs⟩

/-- Intersection kills the scalar translation in a translated-curve argument. -/
theorem MeetsGraphs.no_translation {T : Plane → Plane} {l u c : ℝ}
    (h : MeetsGraphs l u T) {f : ℝ → ℝ} (cf : Continuous f)
    (per : Function.Periodic f (2*π)) (bounds : ∀ α, f α ∈ Icc l u)
    (eq : ∀ α, (T (α,f α)).2 = f (T (α,f α)).1 + c) : c = 0 := by
  obtain ⟨α,hα⟩ := h f cf per bounds
  exact add_left_cancel (show f (T (α,f α)).1 + c = f (T (α,f α)).1 + 0 by
    rw [← eq α,add_zero,hα])

end PlasmaLean.Circular.Construction.Flow
