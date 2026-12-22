/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTransport

/-! # Conservation of both plasma pairings for small frozen deformations -/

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

open Stress PhaseData

def Conserves (S K : Set Space) (Y : Space → Space) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (D B : Space → Space) (J : Space → ℝ),
    (∀ x ∈ K, ContDiffAt ℝ 1 D x) → (∀ x ∈ K, ‖D x‖ ≤ δ) → Frozen S D Y B J →
      (∫ x in S, J x * inner ℝ (B x) (Y (slide D 1 x))) = ∫ x in S, ‖Y x‖^2

theorem conserves {Y : Space → Space} {S K Ω : Set Space} (cp : IsCompact K)
    (sub : S ⊆ K) (inc : K ⊆ Ω) (vac : VacuumField Ω Y) (no : NoThrough S K Y) :
    Conserves S K Y := by
  obtain ⟨δ,pδ,ok⟩ := cp.exists_cthickening_subset_open vac.isOpen inc
  refine ⟨δ,pδ,?_⟩
  intro D B J cd small law
  have mem (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (x) (hx : x ∈ K) : slide D t x ∈ Ω := by
    apply ok
    refine mem_cthickening_of_dist_le _ x _ _ hx ?_
    rw [slide,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (small x hx)
  rw [transported_pair cp sub vac cd mem (vac.contDiffOn.continuousOn.mono inc) no law]
  simp only [real_inner_self_eq_norm_sq]

theorem CurvedStack.conserves {R z S w : ℝ → ℝ → ℝ} {V : Set Space}
    {F G : Space → Space} {L μ P Q H x b : ℝ}
    (s : CurvedStack R z S w V (L • F) G L μ P Q H x b)
    (innerFrame : WallFrame (torusMap R z) (F ∘ torusMap R z) (G ∘ torusMap R z)) :
    Conserves (core R z) (coreSet R z) (L • F) ∧
    Conserves (core S w \ core R z) (shellSet R z S w) (L • G) := by
  obtain ⟨δ,W,_,d,vf,vg,_,_,_,_,outerFrame,_⟩ := s
  have tang {A c : ℝ → ℝ → ℝ} {X : Space → Space} {U : Plane → Plane}
      (e : ∀ q, fderiv ℝ (torusMap A c) q (U q) = (X ∘ torusMap A c) q) :
      TangentTrace A c (L • X) := fun q => ⟨L • U q,by rw [map_smul,e]; rfl⟩
  obtain ⟨_,_,_,_,f,g,_⟩ := innerFrame
  obtain ⟨_,_,_,_,h,_⟩ := outerFrame
  exact ⟨Persist.conserves (coreSet_compact d) (fun _ m => Or.inl (subset_closure m)) (core_sub d)
    vf (core_noThrough d vf (tang f)),Persist.conserves (shellSet_compact d)
    (fun _ m => Or.inl (Or.inl ⟨subset_closure m.1,m.2⟩)) (shell_sub d) vg
    (shell_noThrough d vg (tang g) (tang h))⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
