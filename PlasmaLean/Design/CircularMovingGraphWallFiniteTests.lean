/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteIntegral

/-! # Closed-test estimates with additional magnetic fluxes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

private theorem compare {D : Set Space} {B U V : Space → Space}
    (s : Side D B) (m : NullFlux D U) (c : ContDiff ℝ 1 V)
    {A : Space → Space} (test : ClosedTest (closure D) A) {E : ℝ}
    (le : Load.energy D (response V B U) ≤ E) :
    (∫ x in D, ⟪frozen V B x,A x⟫)^2 ≤ E * ∫ x in D, ‖A x‖^2 := by
  have a := (test.mem s.cp).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have f := frozen_mem s c
  have r : MemLp (response V B U) 2 (volume.restrict D) := m.mem.add f
  have pair {R S : Space → Space} (i : MemLp R 2 (volume.restrict D))
      (j : MemLp S 2 (volume.restrict D)) :
      ⟪i.toLp R,j.toLp S⟫ = ∫ x in D, ⟪R x,S x⟫ := by
    rw [shell_inner]
    exact integral_congr_ae (i.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])
  have w := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (r.toLp _) (a.toLp _)) 2
  rw [sq_abs,mul_pow,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    pair r a,pair r r,pair a a] at w
  simp only [real_inner_self_eq_norm_sq] at w
  have eq : (∫ x in D, ⟪response V B U x,A x⟫) = ∫ x in D, ⟪frozen V B x,A x⟫ := by
    simp only [response,Pi.add_apply,inner_add_left,integral_add (pair_int m.mem a)
      (pair_int f a),m.test A test,zero_add]
  rw [eq] at w
  exact w.trans (mul_le_mul_of_nonneg_right le (integral_nonneg fun _ => sq_nonneg _))

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

/-- Squared norm of the Eulerian first-order magnetic changes in the
three regions, evaluated on the actual finite pulled fields. -/
def magnetic (v : TraceVacuum l j A M G F) (W : Set Space) (H V X Y Z : Space → Space) :=
  Load.energy (core v.R v.z) (response V v.F X) +
  Load.energy (core v.S v.w \ core v.R v.z) (response V v.G Y) +
  Load.energy (W \ core v.S v.w) (response V (H+v.correction.Y) Z)

include u in
theorem tests (d : WallMotion i o Ψ W f g V V V)
    (x : NullFlux (core v.R v.z) X)
    (y : NullFlux (core v.S v.w \ core v.R v.z) Y)
    (z : NullFlux (W \ core v.S v.w) Z) :
    WallTests (torusMap v.R v.z) (torusMap v.S v.w) v.F v.G (H+v.correction.Y)
      (core v.R v.z) (core v.S v.w) W f g (magnetic v W H V X Y Z) := by
  have pos (D : Set Space) (B : Space → Space) : 0 ≤ Load.energy D B :=
    integral_nonneg fun _ => sq_nonneg _
  have a := pos (core v.R v.z) (response V v.F X)
  have b := pos (core v.S v.w \ core v.R v.z) (response V v.G Y)
  have c := pos (W \ core v.S v.w) (response V (H+v.correction.Y) Z)
  refine ⟨add_nonneg (add_nonneg a b) c,?_,?_,?_⟩
  · intro A t
    have normal (r) : ⟪v.F (movedPoint Ψ i r),movedNormal Ψ i r⟫ = 0 := by
      rw [u.first,v.trace₁]
      exact u.reg.tangent_perp i (K:=torusMap v.R v.z) (congrFun u.first) r (v.tangent₁ r)
    have h := u.reg.closed_core_local i u.ref.oi u.axis u.ref.dom.ci d.cx v.coreVac.isOpen
      (by rw [u.inner]; exact v.dom.first) v.coreVac.contDiffOn normal d.first
      (A:=A) (by rwa [u.inner])
    rw [wallPair,u.inner,u.first] at h
    unfold facePair
    rw [← h]
    exact compare (inner_side v) x d.cx t
      ((le_add_of_nonneg_right b).trans (le_add_of_nonneg_right c))
  · intro A t
    have inside (r) : ⟪v.G (movedPoint Ψ i r),movedNormal Ψ i r⟫ = 0 := by
      rw [u.first,v.trace₂]
      exact u.reg.tangent_perp i (K:=torusMap v.R v.z) (congrFun u.first) r (v.tangent₂ r)
    have outside (r) : ⟪v.G (movedPoint Ψ o r),movedNormal Ψ o r⟫ = 0 := by
      rw [u.last,v.trace₃]
      exact u.reg.tangent_perp o (K:=torusMap v.S v.w) (congrFun u.last) r (v.tangent₃ r)
    have e : Ψ '' (core o.R o.z \ core i.R i.z) = core v.S v.w \ core v.R v.z := by
      rw [image_sdiff Ψ.injective,u.inner,u.outer]
    have sub : closure (core v.S v.w \ core v.R v.z) ⊆ closure (core v.S v.w) \ core v.R v.z :=
      closure_minimal (fun _ m => ⟨subset_closure m.1,m.2⟩) (isClosed_closure.sdiff v.dom.oi)
    have h := u.reg.closed_shell_local i o u.ref.oi u.ref.oo u.axis u.ref.dom.ci u.ref.dom.co
      u.ref.nest d.cy v.shellVac.isOpen (by rw [e]; exact sub.trans v.dom.middle)
      v.shellVac.contDiffOn inside outside d.inner d.outer (A:=A) (by rwa [e])
    unfold wallPair at h
    rw [e,u.first,u.last] at h
    unfold facePair
    rw [sub_sq_comm,← h]
    exact compare (middle_side u) y d.cy t
      ((le_add_of_nonneg_left a).trans (le_add_of_nonneg_right c))
  intro A t
  obtain ⟨_,vac,sub,j⟩ := u.pressure.2.2.1
  have h := vacuum_work v u.ref u.axis u.reg u.last u.outer u.wall.op u.wall.cp u.wall.inside
    u.gap vac sub j d t
  rw [← neg_sq,← h]
  exact compare (outer_side u) z d.cz t (le_add_of_nonneg_left (add_nonneg a b))

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
