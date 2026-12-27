/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallDriftCore

/-! # A tangential flow preserving the moved interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Metric Persist
namespace Persist.GraphMetric
open CoilControl SmoothBoundary Frequency CurvedFace
open scoped RealInnerProductSpace NNReal
namespace WallPath
open Fields.QSRank


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K R : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H Z : Space → Space}
    {v : TraceVacuum l j A B G F}

private theorem face_curve (data : WallData v H μ p q b i o U J D R Ψ C)
    (tan : ∀ z, ⟪Z (movedPoint Ψ i z),movedNormal Ψ i z⟫ = 0)
    {Y : Space → Space} (eq : ∀ x ∈ closure (core v.R v.z), Y =ᶠ[𝓝 x] Z) :
    ∀ y ∈ range (torusMap v.R v.z),
      ∃ c : ℝ → Space, c 0 = y ∧ HasDerivAt c (Y y) 0 ∧ ∀ s, c s ∈ range (torusMap v.R v.z) := by
  rintro _ ⟨z,rfl⟩
  have mem : torusMap v.R v.z z ∈ closure (core v.R v.z) := by
    rw [← data.first,← data.inner,← Ψ.image_closure,i.closure_core_eq data.ref.oi]
    exact ⟨_,Or.inr (mem_range_self z),rfl⟩
  have per (w : Plane) : ⟪fderiv ℝ (torusMap v.R v.z) z w,movedNormal Ψ i z⟫ = 0 :=
    data.reg.tangent_perp i (K := torusMap v.R v.z) (congrFun data.first) z ⟨w,rfl⟩
  have orth : ⟪Y (torusMap v.R v.z z),movedNormal Ψ i z⟫ = 0 := by
    rw [(eq _ mem).self_of_nhds,← data.first]
    exact tan z
  obtain ⟨w,hw⟩ := Persist.tangent_of_normal_zero (v.dom.inner.immersion z)
    (data.reg.normal_unit i z) per orth
  have d : DifferentiableAt ℝ (torusMap v.R v.z) z :=
    data.first ▸ (data.reg.point_smooth i).differentiable (by norm_num) z
  have h : HasDerivAt (fun s : ℝ => z + s • w) w 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add z
  refine ⟨fun s => torusMap v.R v.z (z+s • w),by simp,?_,fun _ => mem_range_self _⟩
  have a : HasFDerivAt (torusMap v.R v.z) (fderiv ℝ (torusMap v.R v.z) z) (z+(0:ℝ) • w) :=
    by simpa using d.hasFDerivAt
  rw [← hw]
  exact a.comp_hasDerivAt (l := torusMap v.R v.z) 0 h

/-- Any C² field tangent to the moved inner sheet generates a C² slide
preserving the entire inner plasma domain. Its velocity agrees with the
prescribed one up to the sheet. The inverse is the opposite-time map. -/
theorem drift_group (data : WallData v H μ p q b i o U J D R Ψ C) (cz : ContDiff ℝ 2 Z)
    (tan : ∀ z, ⟪Z (movedPoint Ψ i z),movedNormal Ψ i z⟫ = 0) :
    ∃ Φ : ℝ → Space ≃ₜ Space, Φ 0 = Homeomorph.refl _ ∧
      ContDiff ℝ 2 (fun a : ℝ × Space => Φ a.1 a.2) ∧
      (∀ x ∈ closure (core v.R v.z), HasDerivAt (fun s => Φ s x) (Z x) 0) ∧
      (∀ s, (Φ s).symm = Φ (-s)) ∧
      ∀ s, Φ s '' core v.R v.z = core v.R v.z ∧
        ∀ x ∈ closure (core v.R v.z), 0 < (fderiv ℝ (Φ s) x).det := by
  have k : IsCompact (closure (core v.R v.z)) := by
    rw [← data.inner,← Ψ.image_closure]
    exact data.ref.dom.ci.image Ψ.continuous
  have ks : IsCompact (range (torusMap v.R v.z)) := by
    rw [← data.first,show movedPoint Ψ i = Ψ ∘ i.toTestFace.map from rfl,range_comp]
    exact i.emb.periodicTorus.isCompact_range_torusMap.image Ψ.continuous
  obtain ⟨Y,cY,kY,eq⟩ := cut_regular k isOpen_univ (subset_univ _) le_rfl cz.contDiffOn
  obtain ⟨P,cP,dP⟩ := compact_flow cY kY
  have keep := flow_maps P cP dP ks (face_curve data tan eq)
  refine ⟨P.toHomeomorph,Homeomorph.ext fun x => P.map_zero_apply x,cP,?_,fun _ => Homeomorph.ext fun _ => rfl,fun s =>
    ⟨flow_core P cP keep s,fun x _ => flow_positive P cP s x⟩⟩
  intro x hx
  rw [← (eq x hx).self_of_nhds]
  exact dP x

/-- The interface-preserving path with the derivative and Jacobian data
needed for the material variation. -/
theorem drift (data : WallData v H μ p q b i o U J D R Ψ C) (cz : ContDiff ℝ 2 Z)
    (tan : ∀ z, ⟪Z (movedPoint Ψ i z),movedNormal Ψ i z⟫ = 0) :
    ∃ Φ : ℝ → Space ≃ₜ Space, Φ 0 = Homeomorph.refl _ ∧
      ContDiff ℝ 2 (fun a : ℝ × Space => Φ a.1 a.2) ∧
      (∀ x ∈ closure (core v.R v.z), HasDerivAt (fun s => Φ s x) (Z x) 0) ∧
      ∀ s, Φ s '' core v.R v.z = core v.R v.z ∧
        ∀ x ∈ closure (core v.R v.z), 0 < (fderiv ℝ (Φ s) x).det := by
  obtain ⟨Φ,e,c,h,_,r⟩ := drift_group data cz tan
  exact ⟨Φ,e,c,h,r⟩

end WallPath
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
