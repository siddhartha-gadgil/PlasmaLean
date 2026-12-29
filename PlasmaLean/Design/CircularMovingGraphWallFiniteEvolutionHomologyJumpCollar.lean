/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyJumpIntegral

/-! # A common Eulerian test for distinct material maps in a moving collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Jump

variable {r μ p ρ γ t : ℝ} {P : ℝ → Space ≃ₜ Space} {D Ω : Set Space}
    {V X B : Space → Space} {c x : Space}

variable {E : Set Space} {m : Paths}


/-- A single-time dilation and translation on the two sides of the
interface. No map is prescribed outside its own material domain. -/
structure Collar (D E Ω : Set Space) (r : ℝ) (c : Space) (m : Paths) (t : ℝ) : Prop where
  positive : 0 < r
  opened : IsOpen Ω
  contains : frontier D ⊆ Ω
  inside : Ω ⊆ E
  inner : EqOn (m.inner t) (fun y => r • y + c) (Ω ∩ D)
  shell : EqOn (m.shell t) (fun y => r • y + c) (Ω ∩ (E \ D))

/-- No relabeling requirement at the inner or outer sheet. -/
structure Images (D E : Set Space) (m : Paths) (t : ℝ) : Prop where
  inner : m.inner t '' D = m.gap t '' D
  shell : m.shell t '' (E \ D) = m.gap t '' (E \ D)

def transported (r : ℝ) (c : Space) (V : Space → Space) (x : Space) :=
  V (r⁻¹ • (x-c))

theorem transported_smooth (r : ℝ) (c : Space) (h : ContDiff ℝ 1 V) :
    ContDiff ℝ 1 (transported r c V) :=
  h.comp ((contDiff_id.sub contDiff_const).const_smul _)

theorem transported_eq (pr : 0 < r) (v : tsupport V ⊆ Ω)
    {F G : Space ≃ₜ Space} (eq : EqOn F (fun y => r • y + c) (Ω ∩ D))
    (i : F '' D = G '' D) (u : ∀ y ∈ Ω, r • y + c ∈ G '' D → y ∈ D) :
    EqOn (transported r c V ∘ F) V D := by
  intro x hx
  let y := r⁻¹ • (F x-c)
  have h : r • y + c = F x := by
    dsimp only [y]
    rw [smul_inv_smul₀ pr.ne',sub_add_cancel]
  change V y = V x
  by_cases hy : y ∈ Ω
  · have l := u y hy (by rw [h,← i]; exact mem_image_of_mem _ hx)
    have e : F y = F x := (eq ⟨hy,l⟩).trans h
    rw [F.injective e]
  have k : x ∉ Ω := by
    intro b
    have e : y = x := by
      dsimp only [y]
      rw [eq ⟨b,hx⟩,add_sub_cancel_right,inv_smul_smul₀ pr.ne']
    exact hy (e.symm ▸ b)
  rw [image_eq_zero_of_notMem_tsupport (fun z => hy (v z)),
    image_eq_zero_of_notMem_tsupport (fun z => k (v z))]

variable (h : Collar D E Ω r c m t) (g : Images D E m t)
include h g

theorem Collar.pull (nest : D ⊆ E) (v : tsupport V ⊆ Ω) :
    EqOn (transported r c V ∘ m.inner t) V D ∧
    EqOn (transported r c V ∘ m.shell t) V (E \ D) ∧
    EqOn (transported r c V ∘ m.gap t) 0 Eᶜ := by
  have l (x y) (hy : y ∈ Ω) (q : m.gap t x = r • y + c) :
      x ∈ E ∧ (x ∈ D ↔ y ∈ D) := by
    by_cases b : y ∈ D
    · have e : m.gap t x ∈ m.gap t '' D := by
        rw [q,← g.inner]
        exact ⟨y,b,h.inner ⟨hy,b⟩⟩
      have j := (m.gap t).injective.mem_set_image.mp e
      exact ⟨nest j,iff_of_true j b⟩
    have a : y ∈ E \ D := ⟨h.inside hy,b⟩
    have e : m.gap t x ∈ m.gap t '' (E \ D) := by
      rw [q,← g.shell]
      exact ⟨y,a,h.shell ⟨hy,a⟩⟩
    have j := (m.gap t).injective.mem_set_image.mp e
    exact ⟨j.1,iff_of_false j.2 b⟩
  refine ⟨transported_eq h.positive v h.inner g.inner ?_,
    transported_eq h.positive v h.shell g.shell ?_,?_⟩
  · rintro y hy ⟨x,hx,e⟩
    exact (l x y hy e).2.mp hx
  · rintro y hy ⟨x,hx,e⟩
    exact ⟨h.inside hy,fun b => hx.2 ((l x y hy e).2.mpr b)⟩
  intro x hx
  apply image_eq_zero_of_notMem_tsupport (f := V) (x := r⁻¹ • (m.gap t x-c))
  intro b
  exact hx (l x _ (v b) (by rw [smul_inv_smul₀ h.positive.ne',sub_add_cancel])).1

end Jump

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
