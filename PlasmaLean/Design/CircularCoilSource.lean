/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCoilJet
public import PlasmaLean.Design.CircularCoilNearby
public import PlasmaLean.Theory.Fields.FilamentSmooth

/-! # Translated Biot–Savart loops as jet-valued sources -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl

open Fields Set Filter Topology Real
open scoped ContDiff

def LoopOK (K : Set Space) (c : ℝ → Space) : Prop :=
  ContDiff ℝ ∞ c ∧ Function.Periodic c (2*π) ∧
  (∀ s t, c s = c t → ∃ n : ℤ, t = s + 2*π*n) ∧ (∀ t, c t ∉ K) ∧ ∀ t, deriv c t ≠ 0

variable {K : Set Space} {c : ℝ → Space}

theorem LoopOK.compact (ok : LoopOK K c) : IsCompact (range c) := by
  have eq : range c = c '' Icc 0 (2*π) := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨t,rfl⟩
    obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ioc two_pi_pos t 0
    rw [zero_add] at hm
    exact ⟨_, Ioc_subset_Icc_self hm, ok.2.1.sub_zsmul_eq m⟩
  rw [eq]
  exact isCompact_Icc.image ok.1.continuous

theorem LoopOK.smooth (ok : LoopOK K c) (μ I : ℝ) (x : Space) (hx : x ∈ K) :
    ContDiffAt ℝ ∞ (filamentField μ I c 0 (2*π)) x := by
  have op := ok.compact.isClosed.isOpen_compl
  have der : Continuous (deriv c) :=
    (ok.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := (1:ℝ)))
  refine (filamentField_contDiffOn μ I c _ _ op ok.1.continuous.continuousOn
    der.continuousOn (fun y hy t _ => sub_ne_zero.mpr fun e => hy ⟨t,e.symm⟩)).contDiffAt
    (op.mem_nhds ?_)
  rintro ⟨t,rfl⟩
  exact ok.2.2.2.1 t hx

theorem translate_field (μ I : ℝ) (c : ℝ → Space) (v x : Space) :
    filamentField μ I (fun t => c t + v) 0 (2*π) x =
      filamentField μ I c 0 (2*π) (x-v) := by
  simp only [filamentField,filamentKernel,deriv_add_const,sub_sub,add_comm v]

theorem LoopOK.translate {c : ℝ → Space} (ok : LoopOK K c) (v : Space)
    (safe : ∀ t, c t + v ∉ K) : LoopOK K (fun t => c t + v) := by
  refine ⟨ok.1.add contDiff_const,fun t => ?_,fun s t h => ok.2.2.1 s t (add_right_cancel h),safe,?_⟩
  · exact congrArg (fun x => x + v) (ok.2.1 t)
  intro t
  rw [deriv_add_const]
  exact ok.2.2.2.2 t

variable [CompactSpace ↥K]

theorem LoopOK.safe (ok : LoopOK K c) : {v | ∀ t, c t + v ∉ K} ∈ 𝓝 (0 : Space) := by
  have op : IsOpen {p : Space × Space | p.2 + p.1 ∉ K} :=
    (isCompact_iff_compactSpace.mpr (by infer_instance : CompactSpace ↥K)).isClosed.isOpen_compl.preimage
      (continuous_snd.add continuous_fst)
  have inc : ({0} : Set Space) ×ˢ range c ⊆ {p : Space × Space | p.2 + p.1 ∉ K} := by
    rintro ⟨v,x⟩ ⟨hv,hx⟩
    change v = 0 at hv
    obtain ⟨t,ht⟩ := hx
    change c t = x at ht
    subst x v
    simpa using ok.2.2.2.1 t
  obtain ⟨u,w,ou,_,hu,hw,e⟩ := generalized_tube_lemma isCompact_singleton ok.compact op inc
  exact mem_of_superset (ou.mem_nhds (hu (mem_singleton _))) fun v hv t =>
    e (show (v,c t) ∈ u ×ˢ w from ⟨hv,hw (mem_range_self _)⟩)

def loopSource (n : ℕ) (μ : ℝ) (c : ℝ → Space) (ok : LoopOK K c) : Source (Jet K n) where
  curve := c
  smooth := ok.1.of_le (by simp)
  field v := jet K n (filamentField μ 1 (fun t => c t + v) 0 (2*π))
  cont := by
    apply jet_continuous n (f := fun v => filamentField μ 1 (fun t => c t + v) 0 (2*π))
    intro x hx
    change ContDiffAt ℝ ∞ (fun p : Space × Space =>
      filamentField μ 1 (fun t => c t + p.1) 0 (2*π) p.2) (0,x)
    simp only [translate_field]
    apply ContDiffAt.comp (g := filamentField μ 1 c 0 (2*π)) (f := fun p : Space × Space => p.2 - p.1)
    · simpa using ok.smooth μ 1 x hx
    exact contDiffAt_snd.sub contDiffAt_fst
  clearance := {v | ∀ t, c t + v ∉ K}
  safe := ok.safe

@[simp] theorem loopSource_zero (n : ℕ) (μ : ℝ) (c : ℝ → Space) (ok : LoopOK K c) :
    (loopSource n μ c ok).field 0 = jet K n (filamentField μ 1 c 0 (2*π)) := by
  simp [loopSource]

end PlasmaLean.Circular.CoilControl
