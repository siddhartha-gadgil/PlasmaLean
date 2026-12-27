/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphExteriorObservation
public import PlasmaLean.Design.CircularMovingTangentialCurrent
public import PlasmaLean.Design.CircularMovingTangentialApprox

/-! # Exterior curl identity from sharp angular observations -/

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

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient ContDiff

theorem SharpCoordinates.exterior_current {i o : CurvedFace}
    (oo : o.Outward (core o.R o.z)) (axis : circle 0 ∈ core o.R o.z)
    (co : IsCompact (closure (core o.R o.z)))
    (sep : Disjoint (range i.toTestFace.map) (range o.toTestFace.map))
    {u : gradientSpace (core o.R o.z)ᶜ} (sharp : SharpCoordinates o u) :
    ∃ J : BoundaryCurrent 9 o, ∀ A : Space → Space, ContDiff ℝ 2 A → HasCompactSupport A →
      (∫ x in (core o.R o.z)ᶜ, ⟪fieldCurl A x,u.val x⟫) = J.pair A := by
  have r := sharp.realized (weak_cross_exterior o i oo axis co) sep
  obtain ⟨tf,f,ef⟩ := r (1,0)
  obtain ⟨tg,g,eg⟩ := r (0,1)
  obtain ⟨J,rJ⟩ := make_current o (synthesis_smooth (m := 9) (s := 18) (by norm_num) f)
    (synthesis_periodic f) (synthesis_smooth (m := 9) (s := 18) (by norm_num) g)
    (synthesis_periodic g) tf tg ef eg
  exact ⟨J,fun _ ca ka => rJ.exterior_two oo axis co ca ka⟩

theorem SharpCoordinates.moved_exterior_current {i o : CurvedFace}
    (oo : o.Outward (core o.R o.z)) (axis : circle 0 ∈ core o.R o.z)
    (co : IsCompact (closure (core o.R o.z))) (op : IsOpen (core o.R o.z))
    (sep : Disjoint (range i.toTestFace.map) (range o.toTestFace.map))
    {K : Set Space} {Ψ : Space ≃ₜ Space} (h : RegularMove Ψ)
    (fix : ∀ y, y ∉ interior K → Ψ y = y)
    {B : Space → Space} (reg : LocalRegular (core o.R o.z)ᶜ (interior K) B)
    (curl : ∀ x ∈ (core o.R o.z)ᶜ ∩ interior K, fieldCurl B x = 0)
    {u : gradientSpace (core o.R o.z)ᶜ} (sharp : SharpCoordinates o u) :
    ∃ J : BoundaryCurrent 9 o, ∀ A : Space → Space, ContDiff ℝ 2 A → HasCompactSupport A →
      tsupport A ⊆ interior K →
      (∫ x in Ψ '' (core o.R o.z)ᶜ, ⟪fieldCurl A x,transported Ψ (B + u.val) x⟫) =
        fullPair J B (covector Ψ A) := by
  obtain ⟨J,pair⟩ := sharp.exterior_current oo axis co sep
  refine ⟨J,?_⟩
  intro A ca ka sa
  have sp : tsupport (covector Ψ A) ⊆ interior K := by
    have h' : tsupport (covector Ψ A) ⊆ Ψ ⁻¹' tsupport A := by
      apply closure_minimal _ ((isClosed_tsupport _).preimage Ψ.continuous)
      intro y hy
      apply subset_tsupport
      exact fun he => hy (by simp [covector,show A (Ψ y) = 0 from he])
    intro y hy
    by_contra m
    have l : Ψ y ∈ interior K := sa (h' hy)
    rw [fix y m] at l
    exact m l
  have cs := covector_smooth (n := 2) (h.smooth.of_le (by norm_num)) ca
  have ks := covector_compact Ψ ka
  have mo := op.measurableSet.compl
  have eo : range o.toTestFace.map ⊆ (core o.R o.z)ᶜ :=
    fun _ m e => pathComponentIn_subset e m
  obtain ⟨Y,d,hk,e,tan⟩ := reg.curl_test op.isClosed_compl Subset.rfl mo curl cs ks sp
  rw [curl_transport (h.smooth.of_le (by norm_num)) h.invert h.positive mo (ca.of_le (by norm_num)),
    reg.curl_sum op.isClosed_compl Subset.rfl mo cs ks sp,e,
    exterior_gauss o oo axis co d hk,tan o eo,pair _ cs ks]
  rfl

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
