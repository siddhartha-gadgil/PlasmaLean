/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTracePartial

/-! # Renormalizing mild L¹ solutions along characteristics -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace Spatial

open Average (V)
variable {φ a : Base → ℝ} {b : Base → Grad} {x : Space} {T : ℝ}

theorem Partials.truncate (r : Partials φ a b) (p : 0 ≤ T)
    (z : ∀ y s, s ∈ Icc 0 T → T ≤ ‖y-x‖ → φ (y,s) = 0) :
    ∃ ψ : Base → ℝ, ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧
      ∀ y s, s ∈ Icc 0 T → ψ (y,s) = φ (y,s) := by
  let X : ContDiffBump x := ⟨T+1,T+2,by linarith,by linarith⟩
  let Y : ContDiffBump (0:ℝ) := ⟨T+1,T+2,by linarith,by linarith⟩
  refine ⟨fun q => X q.1 * Y q.2 * φ q,
    (((X.contDiff (n:=1)).comp contDiff_fst).mul ((Y.contDiff (n:=1)).comp
      contDiff_snd)).mul r.smooth,?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact
      (X.hasCompactSupport.isCompact.prod Y.hasCompactSupport.isCompact)
    intro y h
    exact ⟨subset_tsupport _ (fun l => h (by simp [l])),
      subset_tsupport _ (fun l => h (by simp [l]))⟩
  intro y s hs
  by_cases l : T ≤ ‖y-x‖
  · simp [z _ _ hs l]
  have e := X.one_of_mem_closedBall (x:=y) (mem_closedBall_iff_norm.mpr
    ((not_le.mp l).le.trans (le_add_of_nonneg_right zero_le_one)))
  have f := Y.one_of_mem_closedBall (x:=s) (mem_closedBall_zero_iff.mpr
    ((Real.norm_of_nonneg hs.1).le.trans (hs.2.trans (le_add_of_nonneg_right zero_le_one))))
  simp [e,f]

def tensor (φ : Base → ℝ) (w : Fin 6 → Space → ℝ) : Weight :=
  fun i z => φ (z.2.1,z.1) * w i z.2.2

variable {w : Fin 6 → Space → ℝ}

theorem tensor_cont (c : ContDiff ℝ 1 φ) (j : ∀ i, ContDiff ℝ 1 (w i)) (i) :
    ContDiff ℝ 1 (tensor φ w i) :=
  (c.comp (show ContDiff ℝ 1 (fun z : ℝ × Point => (z.2.1,z.1)) by fun_prop)).mul
    ((j i).comp (contDiff_snd.comp contDiff_snd))

theorem tensor_compact (c : HasCompactSupport φ) (j : ∀ i, HasCompactSupport (w i)) (i) :
    HasCompactSupport (tensor φ w i) := by
  let f := fun z : Base × Space => (z.1.2,z.1.1,z.2)
  have a : Continuous f := by unfold f; fun_prop
  apply HasCompactSupport.of_support_subset_isCompact ((c.isCompact.prod (j i).isCompact).image a)
  intro z h
  exact ⟨((z.2.1,z.1),z.2.2),⟨subset_tsupport _ (fun l => h (by simp [tensor,l])),
    subset_tsupport _ (fun l => h (by simp [tensor,l]))⟩,rfl⟩

def kick (m q : Fin 6 → ℝ) (D H : Flight.Field) (w : Fin 6 → Space → ℝ)
    (t : ℝ) (z : Phase) :=
  fderiv ℝ (w z.2.1) z.2.2 (Flight.force (m z.2.1) (q z.2.1) D H t (z.1,z.2.2)).2

theorem stream_tensor (m q : Fin 6 → ℝ) (D H : Flight.Field)
    (r : Partials φ a b) {ψ : Base → ℝ}
    (e : ∀ y s, s ∈ Icc 0 T → ψ (y,s) = φ (y,s))
    (j : ∀ i, ContDiff ℝ 1 (w i)) {t : ℝ} (ht : t ∈ Ioo 0 T) (z : Phase) :
    eval (stream m q D H (tensor ψ w)) t z =
      w z.2.1 z.2.2 * (b (z.1,t) (V (m z.2.1) z.2.2) + a (z.1,t)) +
      φ (z.1,t) * kick m q D H w t z := by
  have d := r.joint (z.1,t)
  have k : ψ =ᶠ[𝓝 (z.1,t)] φ := by
    filter_upwards [continuous_snd.continuousAt.eventually
      (Icc_mem_nhds ht.1 ht.2)] with y hy
    exact e _ _ hy
  let X : ℝ × Point := (t,z.1,z.2.2)
  have sx := (ContinuousLinearMap.snd ℝ ℝ Point).hasFDerivAt (x:=X)
  have l := (d.congr_of_eventuallyEq k).comp X
    (((ContinuousLinearMap.fst ℝ Space Space).hasFDerivAt.comp X sx).prodMk
      (ContinuousLinearMap.fst ℝ ℝ Point).hasFDerivAt)
  have g := ((j z.2.1).differentiable one_ne_zero z.2.2).hasFDerivAt.comp X
    ((ContinuousLinearMap.snd ℝ Space Space).hasFDerivAt.comp X sx)
  have u : fderiv ℝ (tensor ψ w z.2.1) X = _ := (l.mul g).fderiv
  unfold eval stream
  change fderiv ℝ (tensor ψ w z.2.1) X _ = _
  rw [u]
  change ψ (z.1,t) * kick m q D H w t z + w z.2.1 z.2.2 *
    (b (z.1,t) (V (m z.2.1) z.2.2) + a (z.1,t)*1) = _
  rw [e _ _ ⟨ht.1.le,ht.2.le⟩,mul_one,add_comm]

end Spatial

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
