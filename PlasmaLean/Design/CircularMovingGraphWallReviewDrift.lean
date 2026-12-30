/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallVariation

/-! # The genuine core flow for every tangential extension -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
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
variable {B V : Space → Space} {x : Space}

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)

variable {X Y : Space → Space} {f g : Label} {Φ : ℝ → Space ≃ₜ Space}

namespace Review

variable {Z : Space → Space}

private theorem face_curve (data : WallData v H μ p q b i o U J D W Ψ C)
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

/-- Use the actual compactly supported generator Z, with no auxiliary
modification of its values away from the plasma. -/
theorem drift (u : WallData v H μ p q b i o U J D W Ψ C)
    (cv : ContDiff ℝ 2 V) (cz : ContDiff ℝ 2 Z) (kz : HasCompactSupport Z)
    (tan : ∀ z, ⟪(X-V) (movedPoint Ψ i z),movedNormal Ψ i z⟫ = 0)
    (eq : ∀ x ∈ closure (core v.R v.z), Z =ᶠ[𝓝 x] X-V) :
    ∃ Θ : ℝ → Space ≃ₜ Space, CorePath (core v.R v.z) V X Θ ∧
      ∀ t x, HasDerivAt (fun s => Θ s x) (Z (Θ t x)) t := by
  obtain ⟨C,h⟩ := (kz.fderiv ℝ).exists_bound_of_continuous (cz.continuous_fderiv (by norm_num))
  have lip : LipschitzWith ⟨C,(norm_nonneg _).trans (h 0)⟩ Z :=
    lipschitzWith_of_nnNorm_fderiv_le (cz.differentiable (by norm_num)) (fun x => h x)
  have sm := TauCeti.contDiff_flowOfLipschitz 1 Z lip (by norm_num; exact cz)
  let P := TauCeti.flowOfLipschitz Z lip
  have cP : ContDiff ℝ 2 (Function.uncurry P) := by norm_num at sm; exact sm
  have dP (t : ℝ) (x : Space) : HasDerivAt (fun s => P s x) (Z (P t x)) t :=
    TauCeti.hasDerivAt_flowOfLipschitz lip x t
  have d (x : Space) : HasDerivAt (fun s => P s x) (Z x) 0 := by
    simpa only [P.map_zero_apply] using dP 0 x
  have ks : IsCompact (range (torusMap v.R v.z)) := by
    rw [← u.first,show movedPoint Ψ i = Ψ ∘ i.toTestFace.map from rfl,range_comp]
    exact i.emb.periodicTorus.isCompact_range_torusMap.image Ψ.continuous
  have keep := flow_maps P cP d ks (face_curve u tan eq)
  have rate x (hx : x ∈ closure (core v.R v.z)) :
      HasDerivAt (fun s => P s x) ((X-V) x) 0 := by
    rw [← (eq x hx).self_of_nhds]
    exact d x
  refine ⟨P.toHomeomorph,⟨Homeomorph.ext fun x => P.map_zero_apply x,cP,rate,
    fun _ => Homeomorph.ext fun _ => rfl,fun s =>
    ⟨flow_core P cP keep s,fun x _ => flow_positive P cP s x⟩,?_⟩,dP⟩
  intro x hx
  have r := rate x hx
  have dv := ((cv.differentiable (by norm_num) (P 0 x)).hasFDerivAt.comp_hasDerivAt 0 r)
  have p := r.add ((hasDerivAt_id' (0:ℝ)).smul dv)
  simpa using! p

end Review

end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
