/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallDefectLoss

/-! # Second-order vacuum defect on the displaced shell -/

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
open scoped RealInnerProductSpace


namespace WallVacuum

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X →ₗ[ℝ] (Space → Space)) {L : Set Space} (t : X)
    {B H : Space → Space} {D Ω P : Set Space}

theorem local_pull (cl : IsCompact L) (fix : ∀ t x, x ∉ L → F t x = 0)
    (sm : ContDiff ℝ 2 (fun p : X × Space => F p.1 p.2))
    (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (op : IsOpen Ω) (sub : closure D ⊆ Ω)
    (cb : ContDiffOn ℝ 1 B Ω) (div : ∀ x ∈ D, fieldDiv B x = 0)
    (b : MemLp B 2 (volume.restrict D))
    (q : MemLp (frozen (F t) B) 2 (volume.restrict D)) :
    ∃ p : ℝ → ShellL2 D, p 0 = b.toLp _ ∧ HasDerivAt p (-q.toLp _) 0 ∧
      ∀ᶠ r in 𝓝 (0:ℝ), ⇑(p r) =ᵐ[volume.restrict D] fluxPull (move F (r • t)) B := by
  obtain ⟨Z,cz,kz,eq⟩ := cut_regular cp op sub (by norm_num) cb
  have dv (x) (hx : x ∈ D) : fieldDiv Z x = 0 := by
    rw [fieldDiv,(eq x (subset_closure hx)).fderiv_eq]
    exact div x hx
  have fr : frozen (F t) Z =ᵐ[volume.restrict D] frozen (F t) B := by
    filter_upwards [ae_restrict_mem md] with x hx
    have e : (fun y => cross (F t y) (Z y)) =ᶠ[𝓝 x] (fun y => cross (F t y) (B y)) := by
      filter_upwards [eq x (subset_closure hx)] with y hy
      rw [hy]
    rw [frozen,frozen,fieldCurl,fieldCurl,e.fderiv_eq]
  have qz := MemLp.ae_eq fr.symm q
  obtain ⟨p,d,h⟩ := pull_l2 F t cl fix sm cp md cz kz dv qz
  have l : qz.toLp _ = q.toLp _ := Lp.ext (qz.coeFn_toLp.trans (fr.trans q.coeFn_toLp.symm))
  rw [l] at d
  have mc : Continuous (fun p : X × Space => move F p.1 p.2) :=
    continuous_snd.add sm.continuous
  have inc : ({0} : Set X) ×ˢ closure D ⊆
      (fun p : X × Space => move F p.1 p.2) ⁻¹' interior {x | Z x = B x} := by
    rintro ⟨y,x⟩ ⟨(rfl : y = 0),hx⟩
    simp only [mem_preimage,move,map_zero,Pi.zero_apply,add_zero]
    exact mem_interior_iff_mem_nhds.mpr (eq x hx)
  obtain ⟨U,V,ou,_,su,sv,uv⟩ := generalized_tube_lemma isCompact_singleton cp
    (isOpen_interior.preimage mc) inc
  have path : Tendsto (fun r : ℝ => r • t) (𝓝 0) (𝓝 (0:X)) := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const t).continuousAt.tendsto
  have he : ∀ᶠ r in 𝓝 (0:ℝ), ⇑(p r) =ᵐ[volume.restrict D] fluxPull (move F (r • t)) B := by
    filter_upwards [h,path.eventually (ou.mem_nhds (su (mem_singleton _)))] with r hr hu
    filter_upwards [hr,ae_restrict_mem md] with x ex hx
    have ee : Z (move F (r • t) x) = B (move F (r • t) x) :=
      interior_subset (mem_preimage.mp (uv (show (r • t,x) ∈ U ×ˢ V from
        ⟨hu,sv (subset_closure hx)⟩)))
    rw [ex,fluxPull,fluxPull,ee]
  refine ⟨p,?_,d,he⟩
  apply Lp.ext
  filter_upwards [he.self_of_nhds,b.coeFn_toLp] with x hx hxb
  have zero : move F 0 = id := by ext; simp [move]
  have det : (ContinuousLinearMap.id ℝ Space).det = 1 := LinearMap.det_id
  rw [hx,hxb,zero_smul,zero,fluxPull,fderiv_id,det,one_smul]
  have inv : (ContinuousLinearMap.id ℝ Space).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ Space,rfl⟩
  exact inv.self_apply_inverse (B x)

end WallVacuum

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
