/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCascadeWindow

/-! # Boundary estimates for all low orbit jets of the nonlinear correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace


namespace GraphMetric

open AmbientShift PhaseData

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : X →ₗ[ℝ] (Space → Space)) {U L Ω : Set Space} {B : Space → Space}
    {i : CurvedFace} {P Q : AmbientShift} {n : ℕ}

/-- All low angular derivatives have two Cartesian derivatives on a common
compact neighborhood of the face, for every domain-preserving action. -/
def CollarH2 (U : Set Space) (B : Space → Space) (i : CurvedFace) (n : ℕ) : Prop :=
  ∃ K : Set Space, IsCompact K ∧ range i.toTestFace.map ⊆ interior K ∧
    ∀ᶠ t in 𝓝 (0:X), ∀ v : gradientSpace U, WeakCorrection D U B t v →
      ∀ R : AmbientShift, (∀ s, R.move s '' U = U) → ∀ j ≤ n,
        ContDiffAt ℝ j (fun s => R.pullGradient U s v) 0 ∧
        VectorH (U ∩ K) 2 (iteratedDeriv j (fun s => R.pullGradient U s v) 0)

variable (cp : IsCompact L) (sm : ContDiff ℝ 2 (fun p : X × Space => D p.1 p.2))
    (fix : ∀ t y, y ∉ L → D t y = 0) (sp : ∀ t, ContDiff ℝ (↑(n+4 : ℕ)) (D t))
    (op : IsOpen Ω) (cb : ContDiffOn ℝ (↑(n+3 : ℕ)) B Ω)

include cp sm fix sp op cb

/-- Realize the actual nonlinear correction as the first level of a hierarchy
with the prescribed number of spatial derivatives. -/
theorem correction_cascade (mu : MeasurableSet U) (sub : closure U ∩ L ⊆ Ω) :
    ∀ᶠ t in 𝓝 (0:X), ∀ v : gradientSpace U, WeakCorrection D U B t v →
      ∃ A : ShapeCoefficient, (∀ x, A x = metric D t x) ∧ MatrixData (3+n) A ∧
        (matrix U A).IsInvertible ∧ Cascade A (3+n) (matrix U A v) := by
  obtain ⟨A,c,e⟩ := graph_metric D cp sm fix
  have i0 : (compress U A 0).IsInvertible := by
    rw [compress_zero D U e.self_of_nhds]
    exact ⟨ContinuousLinearEquiv.refl ℝ (gradientSpace U),rfl⟩
  filter_upwards [e,(compress_smooth U c).continuousAt.eventually i0.eventually_nhds,
    metric_spatial D cp sm fix (3+n)] with t et it reg v sol
  have ca := reg (by rw [← Nat.cast_succ,show (3+n).succ=n+4 by omega]; exact sp t)
  obtain ⟨F,cf,kf,ef⟩ := local_source D cp fix op sub
    (show ContDiffOn ℝ (↑(3+n : ℕ)) B Ω from by rw [Nat.add_comm]; exact cb) ca
  have cm : ContDiff ℝ (↑(3+n : ℕ)) (⇑(A t)) := by
    rw [show ⇑(A t) = metric D t from funext et]; exact ca
  have off (y : Space) (hy : y ∉ L) : A t y = ContinuousLinearMap.id ℝ Space :=
    (et y).trans (metric_off D cp fix t y hy)
  refine ⟨A t,et,⟨cm,L,cp,_,off⟩,it,.source _ F cf kf ?_⟩
  intro u
  change ⟪compress U A t v,testMap U u⟫ = _
  rw [compress_pair D U et,sol]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem mu,testVector_ae U u] with y hy hu
  rw [ef y hy]
  exact congrArg (fun z => ⟪B y - metric D t y (B y),z⟫) hu

theorem correction_near_two (mu : MeasurableSet U) (sub : closure U ∩ L ⊆ Ω)
    (hp : P.Translates i (1,0)) (hq : Q.Translates i (0,1))
    (inv : ∀ t, P.move t '' U = U) (inq : ∀ t, Q.move t '' U = U) :
    CollarH2 D U B i n := by
  obtain ⟨K,ck,inc,b⟩ := frame_near D cp sm fix hp hq
  refine ⟨K,ck,inc,?_⟩
  filter_upwards [b,correction_cascade D cp sm fix sp op cb mu sub] with t nz reg v sol R inr j hj
  obtain ⟨A,eq,ca,ia,h⟩ := reg v sol
  have ell (x) (hx : x ∈ K) : ⟪P.angularNormal Q x,A x (P.angularNormal Q x)⟫ ≠ 0 := by
    rw [eq]; exact (nz x hx).ne'
  have le : 3+j ≤ 3+n := by omega
  exact ⟨((h.orbit mu inr ca ia).of_le
    (by exact_mod_cast (show j ≤ 3+n by omega) : (↑j : WithTop ℕ∞) ≤ ↑(3+n : ℕ))).contDiffAt,
    (h.lower le).two_iterated mu ck inv inq ell ia j (ca.lower le) R inr⟩

end GraphMetric
end PlasmaLean.Circular.Construction.Flow.Persist
