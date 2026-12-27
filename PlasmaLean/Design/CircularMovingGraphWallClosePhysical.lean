/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallCloseHeights

/-! # Closability of the fixed-wall perturbation operator -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallClose

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W Ω : Set Space} {l μ p q : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space} {X Y Z : ℕ → Space → Space} {f g : ℕ → Label}
    (v : TraceVacuum l j A B G F)

/-- Sequential graph criterion for the physical strain. The vacuum law uses all
closed tests and the two plasma displacements can slip independently. No
hypothesis about convergence of heights is needed for these five components. -/
theorem physical (r : ReferenceStack i o l μ p q U V D)
    (axis : circle 0 ∈ core i.R i.z) (reg : RegularMove Ψ)
    (mo : movedPoint Ψ o = torusMap v.S v.w)
    (ei : Ψ '' core i.R i.z = core v.R v.z) (eo : Ψ '' core o.R o.z = core v.S v.w)
    (cw : IsCompact (closure W)) (gap : closure (core v.S v.w) ⊆ W)
    (vac : VacuumField Ω H) (sub : K ⊆ Ω)
    (d : ∀ n, WallMotion i o Ψ W (f n) (g n) (X n) (Y n) (Z n))
    {T : ℕ → ShellL2 (W \ core v.S v.w)}
    (ls : ∀ n, WallVacuum.Least (W \ core v.S v.w)
      (fun a => -facePair (torusMap v.S v.w) (H+v.correction.Y) (g n) a) (T n))
    (x : Strong (core v.R v.z) X 0)
    (y : Strong (core v.S v.w \ core v.R v.z) Y 0)
    {u : ShellL2 (core v.R v.z)} {b : ShellL2 (core v.S v.w \ core v.R v.z)}
    {p₁ : L2box (core v.R v.z) ℝ} {p₂ : L2box (core v.S v.w \ core v.R v.z) ℝ}
    {t : ShellL2 (W \ core v.S v.w)}
    (mx : Strong (core v.R v.z) (fun n => frozen (X n) v.F) u)
    (my : Strong (core v.S v.w \ core v.R v.z) (fun n => frozen (Y n) v.G) b)
    (dx : Strong (core v.R v.z) (fun n => fieldDiv (X n)) p₁)
    (dy : Strong (core v.S v.w \ core v.R v.z) (fun n => fieldDiv (Y n)) p₂)
    (lt : Tendsto T atTop (𝓝 t)) :
    u = 0 ∧ b = 0 ∧ p₁ = 0 ∧ p₂ = 0 ∧ t = 0 := by
  have cp : IsCompact (closure (core v.S v.w \ core v.R v.z)) :=
    v.dom.co.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
  have a : ∀ᵐ z ∂volume.restrict (core v.R v.z), z ∈ interior (core v.R v.z) := by
    rw [v.dom.oi.interior_eq]
    exact ae_restrict_mem v.dom.oi.measurableSet
  have h := middle_ae i r.oi reg ei v.dom.oi v.dom.oo
  have m : closure (core v.S v.w \ core v.R v.z) ⊆ closure (core v.S v.w) \ core v.R v.z :=
    closure_minimal (fun _ z => ⟨subset_closure z.1,z.2⟩) (isClosed_closure.sdiff v.dom.oi)
  have zx := div_close v.dom.ci a (fun n => (d n).cx) x dx
  have zy := div_close cp h (fun n => (d n).cy) y dy
  refine ⟨frozen_close v.dom.ci a v.coreVac.isOpen v.dom.first v.coreVac.contDiffOn
      (fun n => (d n).cx) x mx,
    frozen_close cp h v.shellVac.isOpen (m.trans v.dom.middle) v.shellVac.contDiffOn
      (fun n => (d n).cy) y my,zx,zy,?_⟩
  rw [zx] at dx
  rw [zy] at dy
  have ct : IsCompact (closure (W \ core v.S v.w)) :=
    cw.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
  have inc : range (torusMap v.S v.w) ⊆ closure (W \ core v.S v.w) := by
    rintro z ⟨w,rfl⟩
    apply subset_closure
    rw [← mo,← eo]
    constructor
    · apply gap
      rw [← eo,← Ψ.image_closure,o.closure_core_eq r.oo]
      exact mem_image_of_mem _ (Or.inr (mem_range_self w))
    rintro ⟨z,hz,e⟩
    exact disjoint_left.mp o.core_off.symm (mem_range_self w)
      ((show z = o.toTestFace.map w from Ψ.injective e) ▸ hz)
  have c : ContDiffOn ℝ 1 (H+v.correction.Y) Ω :=
    (vac.contDiffOn.of_le (by norm_num)).add v.correction.cy.contDiffOn
  apply vacuum_close ct ls lt
  apply vacuum_decay v.dom.outer.periodicTorus.isCompact_range_torusMap inc vac.isOpen
    (fun z hz => sub (v.dom.outside hz).2) c
  intro φ cφ
  rw [← mo]
  exact (heights r axis reg ei eo d x y dx dy cφ).2

end WallClose
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
