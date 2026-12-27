/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphLoadSmooth
public import PlasmaLean.Design.CircularMovingGraphMovedJump
public import PlasmaLean.Design.CircularMovingGraphMovedActual
public import PlasmaLean.Design.CircularMovingGraphCoilFrames

/-! # Ideal energy on displaced pressure interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric


open Frequency



open Stress Fields.CylAlgebra

open TraceProduct



open Fields.QSRank
variable {K : Set Space} {n : ℕ} {j : Jet K n} {A B D E : Map3} {l : ℝ}

def movedQuadratic (v : TraceVacuum l j A B D E) (H : Space → Space)
    (N M : Map3) (h k : Label) (V W Z : Space → Space) (μ γ p q : ℝ) :=
  let I := core v.R v.z
  let O := core v.S v.w
  let P := normalJump (Forms.torusMap v.R v.z) N v.F v.G
  let Q := normalJump (Forms.torusMap v.S v.w) M v.G (H+v.correction.Y)
  μ⁻¹ * (Load.energy I (frozen V v.F) + Load.energy (O \ I) (frozen W v.G) +
    Load.energy Oᶜ Z + Load.potential P h + Load.potential Q k) +
    γ * p * (∫ x in I, fieldDiv V x ^ 2) +
    γ * q * (∫ x in O \ I, fieldDiv W x ^ 2)

def ExteriorTest (v : TraceVacuum l j A B D E) (H : Space → Space)
    (k : Label) (Z : Space → Space) :=
  MemLp Z 2 (volume.restrict (core v.S v.w)ᶜ) ∧
    ∀ u : Space → ℝ, ContDiff ℝ 2 u → HasCompactSupport u →
      (∫ x in (core v.S v.w)ᶜ, ⟪Z x, gradient u x⟫) =
        -SmoothBoundary.cell (fun r =>
          let T := Forms.torusMap v.S v.w
          k r * fderiv ℝ u (T r) (faceJac T r • (H+v.correction.Y) (T r)))

def IdealHigh (v : TraceVacuum l j A B D E) (H : Space → Space)
    (N M : Map3) (μ p q : ℝ) :=
  ∃ (L : Finset FaceMode) (C : ℝ), 0 < C ∧
    ∀ (h k : Label), ContDiff ℝ 1 h → Periodic h → ContDiff ℝ 1 k → Periodic k →
    (∀ r ∈ L, loadCoeff h r = 0) → (∀ r ∈ L, loadCoeff k r = 0) →
    ∀ (V W Z : Space → Space), ContDiff ℝ 1 V → ContDiff ℝ 1 W →
    (∀ r, ⟪V (Forms.torusMap v.R v.z r),N r⟫ = h r) →
    (∀ r, ⟪W (Forms.torusMap v.R v.z r),N r⟫ = h r) →
    (∀ r, ⟪W (Forms.torusMap v.S v.w r),M r⟫ = k r) →
    ExteriorTest v H k Z →
    ∀ γ : ℝ, 0 ≤ γ →
      let Q := movedQuadratic v H N M h k V W Z μ γ p q
      0 ≤ Q ∧ ∀ S T : Finset FaceMode,
        modeMass S (loadCoeff h) + modeMass T (loadCoeff k) ≤ C * Q

theorem ideal_high_moved {i o : CurvedFace} {U Z Ω P : Set Space} {μ p q : ℝ}
    {Ψ : Space ≃ₜ Space} {H : Space → Space} {R : ℝ}
    (v : TraceVacuum l j A B D E) (reg : RegularMove Ψ)
    (ref : ReferenceStack i o l μ p q U Z Ω) (axis : circle 0 ∈ core i.R i.z)
    (mi : ∀ q, Ψ (i.toTestFace.map q) = Forms.torusMap v.R v.z q)
    (mo : ∀ q, Ψ (o.toTestFace.map q) = Forms.torusMap v.S v.w q)
    (ei : Ψ '' core i.R i.z = core v.R v.z)
    (eo : Ψ '' core o.R o.z = core v.S v.w)
    (fix : EqOn Ψ id (ball (0 : Space) R)ᶜ)
    (off : Disjoint (range i.toTestFace.map) (range o.toTestFace.map))
    (vac : VacuumField P H) (sub : K ⊆ P)
    (fr : FluxFrame (Forms.torusMap v.R v.z)
      (v.F ∘ Forms.torusMap v.R v.z) (v.G ∘ Forms.torusMap v.R v.z))
    (gr : FluxFrame (Forms.torusMap v.S v.w) (v.G ∘ Forms.torusMap v.S v.w)
      ((H+v.correction.Y) ∘ Forms.torusMap v.S v.w))
    (pm : 0 < μ) (pp : 0 ≤ p) (pq : 0 ≤ q) :
    IdealHigh v H (movedNormal Ψ i) (movedNormal Ψ o) μ p q := by
  obtain ⟨cj,cl⟩ := moved_jumps v reg mi mo vac sub
  obtain ⟨L,C,pc,hi⟩ := Load.smooth_pair reg fix off mi mo
    (v.dom.inner.contDiff_torusMap.of_le (by norm_num))
    (v.dom.outer.contDiff_torusMap.of_le (by norm_num)) fr gr _ _ cj cl
  refine ⟨L,C*μ,by positivity,?_⟩
  intro h k ch ph ck pk zh zk V W Y cv cw pi pw po ext γ pg Q
  obtain ⟨a,b,d⟩ := moved_actual v reg ref axis mi mo ei eo cv cw pi pw po
  have x (S T) := hi S T h k ch ph ck pk zh zk v.dom.oi.measurableSet
    (v.dom.oo.measurableSet.diff v.dom.oi.measurableSet) v.dom.oo.measurableSet.compl
    a b d (Load.exterior_side ext.1 ext.2)
  have e (D : Set Space) (V : Space → Space) : 0 ≤ ∫ x in D, fieldDiv V x ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have up (r : ℝ) : μ⁻¹*r ≤ μ⁻¹*r +
      γ*p*(∫ x in core v.R v.z, fieldDiv V x ^ 2) +
      γ*q*(∫ x in core v.S v.w \ core v.R v.z, fieldDiv W x ^ 2) :=
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg pg pp) (e _ _))).trans
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg pg pq) (e _ _)))
  refine ⟨(mul_nonneg (inv_nonneg.mpr pm.le) (x ∅ ∅).2).trans (up _),?_⟩
  intro S T
  apply (x S T).1.trans
  unfold Q movedQuadratic
  dsimp only
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ pc.le
  exact (inv_mul_le_iff₀ pm).mp (up _)

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
