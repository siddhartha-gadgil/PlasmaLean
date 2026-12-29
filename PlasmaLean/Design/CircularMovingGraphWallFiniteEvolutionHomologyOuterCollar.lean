/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterDerivative

/-! # Outer-collar geometry with independent shell and gap parametrizations -/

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

namespace Outer

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}

variable {m : Paths} {Ω : Set Space}


/-- One instantaneous radial motion, prescribed only on the shell side
and on the gap chart's boundary labels. -/
structure Collar (D E W : Set Space) (m : Paths) (t r : ℝ) : Prop where
  shell : ∃ Ω, IsOpen Ω ∧ frontier E ⊆ Ω ∧
    EqOn (m.shell t) (fun y => r • y) (Ω ∩ (E \ D))
  boundary : EqOn (m.gap t) (fun y => r • y) (frontier E)
  small : Relative.Small W (m.gap t)

theorem Ray.preimage (a : Ray E W R V δ M) (hs : s ∈ Ioo (-δ) δ)
    (e : m.gap t '' E = R s '' E) {y : Space} (hx : x ∈ E)
    (q : m.gap t x = (1+s) • y + 0) : y ∈ E := by
  have c := a.scale _ hs
  have u := mem_image_of_mem (m.gap t) hx
  rw [e,q,add_zero] at u
  obtain ⟨z,hz,j⟩ := u
  rw [a.applied hs (subset_closure hz)] at j
  have d := congrArg (fun w : Space => (1+s)⁻¹ • w) j
  simp only [inv_smul_smul₀ c.ne'] at d
  exact d ▸ hz

theorem Ray.pull (a : Ray E W R V δ M) (hs : s ∈ Ioo (-δ) δ)
    (o : IsOpen E) (b : closure D ⊆ E) (j : Ω ⊆ (closure D)ᶜ)
    (e : m.gap t '' E = R s '' E)
    (i : m.shell t '' (E \ D) = m.gap t '' (E \ D))
    (u : EqOn (m.shell t) (fun y => (1+s) • y + 0) (Ω ∩ (E \ D)))
    (v : tsupport X ⊆ Ω) :
    EqOn (Jump.transported (1+s) 0 X ∘ m.shell t) X (E \ D) ∧
    EqOn (Jump.transported (1+s) 0 X ∘ m.gap t) 0 (closure D) := by
  refine ⟨Jump.transported_eq (a.scale _ hs) v u i ?_,?_⟩
  · rintro y hy ⟨x,hx,q⟩
    exact ⟨a.preimage hs e hx.1 q,fun m => j hy (subset_closure m)⟩
  intro x hx
  let y := (1+s)⁻¹ • (m.gap t x - 0)
  change X y = 0
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have q : m.gap t x = (1+s) • y + 0 := by
    dsimp only [y]
    rw [smul_inv_smul₀ (a.scale _ hs).ne',sub_add_cancel]
  have w : y ∈ E \ closure D := ⟨a.preimage hs e (b hx) q,j (v h)⟩
  have z : y ∈ interior (E \ D) :=
    interior_maximal (sdiff_subset_sdiff_right subset_closure) (o.sdiff isClosed_closure) w
  have p := mem_image_of_mem (m.shell t) z
  rw [(m.shell t).image_interior,i,← (m.gap t).image_interior,
    show m.shell t y = m.gap t x from (u ⟨v h,interior_subset z⟩).trans q.symm,
    (m.gap t).injective.mem_set_image] at p
  have g : x ∈ interior Dᶜ := interior_mono (sdiff_subset_compl E D) p
  rw [interior_compl] at g
  exact g hx

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
