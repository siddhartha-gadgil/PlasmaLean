/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallFrozenLocal
public import PlasmaLean.Design.CircularMovingGraphWallVacuumProject
public import PlasmaLean.Design.CircularMovingGraphWallSign
public import PlasmaLean.Design.CircularMovingGraphMovedActual

/-! # Closed-form tests from physical magnetic variations -/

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

/-- Independent ambient extensions. Only the normal displacement must match.
The exterior displacement launches the vacuum variation and vanishes near
the conducting boundary. -/
structure WallMotion (i o : CurvedFace) (Ψ : Space ≃ₜ Space)
    (W : Set Space) (f g : Label) (X Y Z : Space → Space) : Prop where
  cx : ContDiff ℝ 1 X
  cy : ContDiff ℝ 1 Y
  cz : ContDiff ℝ 1 Z
  supp : tsupport Z ⊆ W
  first : ∀ q, ⟪X (movedPoint Ψ i q),movedNormal Ψ i q⟫ = f q
  inner : ∀ q, ⟪Y (movedPoint Ψ i q),movedNormal Ψ i q⟫ = f q
  outer : ∀ q, ⟪Y (movedPoint Ψ o q),movedNormal Ψ o q⟫ = g q
  last : ∀ q, ⟪Z (movedPoint Ψ o q),movedNormal Ψ o q⟫ = g q

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W Ω : Set Space} {l μ p q : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H X Y Z T : Space → Space} {f g : Label}

private theorem normal_label (i : CurvedFace) (reg : RegularMove Ψ)
    (cx : ContDiff ℝ 1 X)
    (a : ∀ q, ⟪X (movedPoint Ψ i q),movedNormal Ψ i q⟫ = f q) :
    ContDiff ℝ 1 f ∧ Periodic f := by
  have c : ContDiff ℝ 1 (movedPoint Ψ i) :=
    (reg.smooth.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 15)).comp i.ak.contDiff
  rw [← funext a]
  refine ⟨(cx.comp c).inner ℝ ((reg.normal_smooth i).of_le (by norm_num)),?_⟩
  have e (z w : Plane) (h : i.toTestFace.map z = i.toTestFace.map w) :
      ⟪X (movedPoint Ψ i z),movedNormal Ψ i z⟫ =
        ⟪X (movedPoint Ψ i w),movedNormal Ψ i w⟫ := by
    rw [movedNormal_descends Ψ i z w h,movedPoint,movedPoint,h]
  exact ⟨fun x y => by simpa using e _ _ (i.emb.periodicTorus.torusMap_add_θ (x,y)),
    fun x y => by simpa using e _ _ (i.emb.periodicTorus.torusMap_add_φ (x,y))⟩

theorem WallMotion.labels (d : WallMotion i o Ψ W f g X Y Z) (reg : RegularMove Ψ) :
    ContDiff ℝ 1 f ∧ Periodic f ∧ ContDiff ℝ 1 g ∧ Periodic g := by
  obtain ⟨a,b⟩ := normal_label i reg d.cx d.first
  exact ⟨a,b,normal_label o reg d.cz d.last⟩

private theorem magnetic_sq (cp : IsCompact (closure D)) (m : MemLp X 2 (volume.restrict D))
    (test : ClosedTest (closure D) Y) {E : ℝ} (le : Load.energy D X ≤ E) :
    (∫ x in D, ⟪X x,Y x⟫)^2 ≤ E * ∫ x in D, ‖Y x‖^2 := by
  have n := (test.mem cp).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have pair {R S : Space → Space} (a : MemLp R 2 (volume.restrict D))
      (b : MemLp S 2 (volume.restrict D)) :
      ⟪a.toLp R,b.toLp S⟫ = ∫ x in D, ⟪R x,S x⟫ := by
    rw [shell_inner]
    exact integral_congr_ae (a.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (m.toLp _) (n.toLp _)) 2
  rw [sq_abs,mul_pow,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    pair m n,pair m m,pair n n] at h
  simp only [real_inner_self_eq_norm_sq] at h
  exact h.trans (mul_le_mul_of_nonneg_right le (integral_nonneg fun _ => sq_nonneg _))

/-- Twice the physical magnetic variation energy in magnetic units.
The third term uses the responding vacuum field, independent of its launch. -/
def wallMagnetic (v : TraceVacuum l j A B G F) (W : Set Space) (X Y T : Space → Space) :=
  Load.energy (core v.R v.z) (frozen X v.F) +
  Load.energy (core v.S v.w \ core v.R v.z) (frozen Y v.G) +
  Load.energy (W \ core v.S v.w) T


variable (v : TraceVacuum l j A B G F)

private theorem middle_sub :
    closure (core v.S v.w \ core v.R v.z) ⊆ closure (core v.S v.w) \ core v.R v.z :=
  closure_minimal (fun _ m => ⟨subset_closure m.1,m.2⟩) (isClosed_closure.sdiff v.dom.oi)

private theorem first_work (r : ReferenceStack i o l μ p q U V D)
    (axis : circle 0 ∈ core i.R i.z) (reg : RegularMove Ψ)
    (mi : movedPoint Ψ i = torusMap v.R v.z)
    (ei : Ψ '' core i.R i.z = core v.R v.z)
    (d : WallMotion i o Ψ W f g X Y Z) {a : Space → Space}
    (ca : ClosedTest (closure (core v.R v.z)) a) :
    (∫ x in core v.R v.z, ⟪frozen X v.F x,a x⟫) = facePair (torusMap v.R v.z) v.F f a := by
  have t (z) : ⟪v.F (movedPoint Ψ i z),movedNormal Ψ i z⟫ = 0 := by
    rw [mi,v.trace₁]
    exact reg.tangent_perp i (K := torusMap v.R v.z) (congrFun mi) z (v.tangent₁ z)
  have pair := reg.closed_core_local i r.oi axis r.dom.ci d.cx v.coreVac.isOpen
    (by rw [ei]; exact v.dom.first) v.coreVac.contDiffOn t d.first (A := a) (by rwa [ei])
  unfold wallPair at pair
  rw [ei,mi] at pair
  exact pair

private theorem middle_work (r : ReferenceStack i o l μ p q U V D)
    (axis : circle 0 ∈ core i.R i.z) (reg : RegularMove Ψ)
    (mi : movedPoint Ψ i = torusMap v.R v.z) (mo : movedPoint Ψ o = torusMap v.S v.w)
    (ei : Ψ '' core i.R i.z = core v.R v.z) (eo : Ψ '' core o.R o.z = core v.S v.w)
    (d : WallMotion i o Ψ W f g X Y Z) {a : Space → Space}
    (ca : ClosedTest (closure (core v.S v.w \ core v.R v.z)) a) :
    (∫ x in core v.S v.w \ core v.R v.z, ⟪frozen Y v.G x,a x⟫) =
      facePair (torusMap v.S v.w) v.G g a - facePair (torusMap v.R v.z) v.G f a := by
  have t (z) : ⟪v.G (movedPoint Ψ i z),movedNormal Ψ i z⟫ = 0 := by
    rw [mi,v.trace₂]
    exact reg.tangent_perp i (K := torusMap v.R v.z) (congrFun mi) z (v.tangent₂ z)
  have u (z) : ⟪v.G (movedPoint Ψ o z),movedNormal Ψ o z⟫ = 0 := by
    rw [mo,v.trace₃]
    exact reg.tangent_perp o (K := torusMap v.S v.w) (congrFun mo) z (v.tangent₃ z)
  have ee : Ψ '' (core o.R o.z \ core i.R i.z) = core v.S v.w \ core v.R v.z := by
    rw [image_sdiff Ψ.injective,ei,eo]
  have pair := reg.closed_shell_local i o r.oi r.oo axis r.dom.ci r.dom.co r.nest d.cy
    v.shellVac.isOpen (by rw [ee]; exact (middle_sub v).trans v.dom.middle) v.shellVac.contDiffOn
    t u d.inner d.outer (A := a) (by rwa [ee])
  unfold wallPair at pair
  rw [ee,mi,mo] at pair
  exact pair

theorem vacuum_work (r : ReferenceStack i o l μ p q U V D)
    (axis : circle 0 ∈ core i.R i.z) (reg : RegularMove Ψ)
    (mo : movedPoint Ψ o = torusMap v.S v.w) (eo : Ψ '' core o.R o.z = core v.S v.w)
    (ow : IsOpen W) (cw : IsCompact (closure W)) (inside : closure W ⊆ interior K)
    (gap : closure (core v.S v.w) ⊆ W)
    (vac : VacuumField Ω H) (sub : K ⊆ Ω) (ej : j = jet K 0 H)
    (d : WallMotion i o Ψ W f g X Y Z) {a : Space → Space}
    (ca : ClosedTest (closure (W \ core v.S v.w)) a) :
    (∫ x in W \ core v.S v.w, ⟪frozen Z (H+v.correction.Y) x,a x⟫) =
      -facePair (torusMap v.S v.w) (H+v.correction.Y) g a := by
  have t (z) : ⟪(H+v.correction.Y) (movedPoint Ψ o z),movedNormal Ψ o z⟫ = 0 := by
    have ev (x : ↥K) : jetValue j x = H x := by rw [ej,jetValue_vacuum vac sub]
    have eq := v.trace₄ z
    rw [ev] at eq
    rw [mo,Pi.add_apply,eq]
    exact reg.tangent_perp o (K := torusMap v.S v.w) (congrFun mo) z (v.tangent₄ z)
  have s : Ψ '' closure (core o.R o.z) ⊆ W := by rw [Ψ.image_closure,eo]; exact gap
  have c : ContDiffOn ℝ 1 (H+v.correction.Y) Ω :=
    (vac.contDiffOn.of_le (by norm_num)).add v.correction.cy.contDiffOn
  have pair := reg.closed_exterior_local o r.oo (r.nest (subset_closure axis)) r.dom.co
    ow cw s d.supp d.cz vac.isOpen ((closure_mono sdiff_subset).trans
      (inside.trans (interior_subset.trans sub))) c t d.last (A := a) (by rwa [eo])
  unfold wallPair at pair
  rw [eo,mo] at pair
  exact pair


/-- Every square-integrable vacuum response with the moments of the launch is
admissible. In particular this includes the orthogonal minimum-energy response. -/
theorem wall_physical (r : ReferenceStack i o l μ p q U V D)
    (axis : circle 0 ∈ core i.R i.z) (reg : RegularMove Ψ)
    (mi : movedPoint Ψ i = torusMap v.R v.z) (mo : movedPoint Ψ o = torusMap v.S v.w)
    (ei : Ψ '' core i.R i.z = core v.R v.z) (eo : Ψ '' core o.R o.z = core v.S v.w)
    (ow : IsOpen W) (cw : IsCompact (closure W)) (inside : closure W ⊆ interior K)
    (gap : closure (core v.S v.w) ⊆ W)
    (vac : VacuumField Ω H) (sub : K ⊆ Ω) (ej : j = jet K 0 H)
    (d : WallMotion i o Ψ W f g X Y Z)
    (mt : MemLp T 2 (volume.restrict (W \ core v.S v.w)))
    (same : WallVacuum.Same (W \ core v.S v.w) (frozen Z (H+v.correction.Y)) T) :
    WallTests (torusMap v.R v.z) (torusMap v.S v.w) v.F v.G (H+v.correction.Y)
      (core v.R v.z) (core v.S v.w) W f g (wallMagnetic v W X Y T) := by
  have cp : IsCompact (closure (core v.S v.w \ core v.R v.z)) :=
    v.dom.co.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
  have ct : IsCompact (closure (W \ core v.S v.w)) :=
    cw.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
  have mx := frozen_local_mem v.dom.ci v.coreVac.isOpen v.dom.first d.cx v.coreVac.contDiffOn
  have my := frozen_local_mem cp v.shellVac.isOpen ((middle_sub v).trans v.dom.middle)
    d.cy v.shellVac.contDiffOn
  have pos (R : Set Space) (b : Space → Space) : 0 ≤ Load.energy R b :=
    integral_nonneg fun _ => sq_nonneg _
  have a := pos (core v.R v.z) (frozen X v.F)
  have b := pos (core v.S v.w \ core v.R v.z) (frozen Y v.G)
  have c := pos (W \ core v.S v.w) T
  refine ⟨add_nonneg (add_nonneg a b) c,?_,?_,?_⟩
  · intro z cz
    rw [← first_work v r axis reg mi ei d cz]
    exact magnetic_sq v.dom.ci mx cz ((le_add_of_nonneg_right b).trans (le_add_of_nonneg_right c))
  · intro z cz
    rw [sub_sq_comm,← middle_work v r axis reg mi mo ei eo d cz]
    exact magnetic_sq cp my cz ((le_add_of_nonneg_left a).trans (le_add_of_nonneg_right c))
  · intro z cz
    rw [← neg_sq,← vacuum_work v r axis reg mo eo ow cw inside gap vac sub ej d cz,← same z cz]
    exact magnetic_sq ct mt cz (le_add_of_nonneg_left (add_nonneg a b))

theorem wall_launch_mem (cw : IsCompact (closure W)) (inside : closure W ⊆ interior K)
    (vac : VacuumField Ω H) (sub : K ⊆ Ω) (cz : ContDiff ℝ 1 Z) :
    MemLp (frozen Z (H+v.correction.Y)) 2 (volume.restrict (W \ core v.S v.w)) :=
  frozen_local_mem (cw.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset))
    vac.isOpen ((closure_mono sdiff_subset).trans (inside.trans (interior_subset.trans sub)))
    cz ((vac.contDiffOn.of_le (by norm_num)).add v.correction.cy.contDiffOn)

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
