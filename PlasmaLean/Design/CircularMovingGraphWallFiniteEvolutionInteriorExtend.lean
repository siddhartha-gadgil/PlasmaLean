/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorFlow

/-! # Extending a velocity from a compact spacetime cylinder -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Interior

variable {Ω K D : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B V : Space → Space} {x : Space}

variable {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space}

/-- Spatial compact support is only needed during the chosen interval.
The C² condition is ambient at points of the active cylinder. -/
structure LocalVelocity (Ω K : Set Space) (I : Set ℝ) (U : ℝ → Space → Space) : Prop where
  op : IsOpen Ω
  cp : IsCompact K
  sub : K ⊆ Ω
  smooth : ∀ t ∈ I, ∀ x ∈ K, ContDiffAt ℝ 2 (Function.uncurry U) (t,x)
  fixed : ∀ t ∈ I, ∀ x ∈ Ω, x ∉ K → U t x = 0

theorem LocalVelocity.extend (a : LocalVelocity Ω K I U) (k : IsCompact I) :
    ∃ Z : ℝ × Space → Space, ContDiff ℝ 2 Z ∧ HasCompactSupport Z ∧
      Prod.snd '' tsupport Z ⊆ Ω ∧ EqOn Z (Function.uncurry U) (I ×ˢ Ω) := by
  let D := {z : ℝ × Space | ContDiffAt ℝ 2 (Function.uncurry U) z} ∩ Prod.snd ⁻¹' Ω
  have op : IsOpen D :=
    (isOpen_iff_mem_nhds.mpr fun z hz =>
      (show ContDiffAt ℝ 2 (Function.uncurry U) z from hz).eventually
        (by norm_num)).inter (a.op.preimage continuous_snd)
  have s : I ×ˢ K ⊆ D := fun z hz => ⟨a.smooth z.1 hz.1 z.2 hz.2,a.sub hz.2⟩
  obtain ⟨δ,p,e⟩ := (k.prod a.cp).exists_cthickening_subset_open op s
  obtain ⟨χ,c,_,u,b⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2)
    isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' p (half_lt_self p) (I ×ˢ K))
  have j : tsupport χ ⊆ cthickening δ (I ×ˢ K) := by
    unfold tsupport
    rw [u]
    exact closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
  have m : HasCompactSupport χ :=
    (k.prod a.cp).cthickening.of_isClosed_subset (isClosed_tsupport χ) j
  refine ⟨χ • Function.uncurry U,contDiff_iff_contDiffAt.mpr ?_,m.smul_right,?_,?_⟩
  · intro z
    by_cases l : z ∈ tsupport χ
    · exact (show ContDiff ℝ 2 χ by simpa using c).contDiffAt.smul (e (j l)).1
    apply (contDiffAt_const (c := (0:Space))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp l] with y hy
    simp [show χ y = 0 from hy]
  · rintro _ ⟨z,hz,rfl⟩
    exact (e (j (tsupport_smul_subset_left χ (Function.uncurry U) hz))).2
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  change χ (t,x) • U t x = U t x
  by_cases l : x ∈ K
  · rw [(b _).mp (thickening_subset_cthickening _ _
      (self_subset_thickening (half_pos p) _ ⟨ht,l⟩)),one_smul]
  rw [a.fixed t ht x hx l,smul_zero]

/-- No separate Lagrangian solvability or global inverse hypothesis
is required of the local Eulerian solution. -/
theorem LocalVelocity.flow (a : LocalVelocity Ω K I U) (k : IsCompact I) :
    ∃ (S : Set Space) (P : ℝ → Space ≃ₜ Space), Patch Ω S P I ∧ Follows Ω I P U := by
  obtain ⟨Z,c,q,b,e⟩ := a.extend k
  obtain ⟨L,l⟩ := Clock.lipschitz c q
  let S := Prod.snd '' tsupport Z
  have h : Patch Ω S (Clock.path l c) I := by
    refine ⟨a.op,q.isCompact.image continuous_snd,b,Clock.regular l c,Clock.initial l c,?_,
      fun t _ x _ => Clock.positive l c t x⟩
    intro t _ x hx
    exact Clock.fixed l c (fun r => image_eq_zero_of_notMem_tsupport
      (fun y => hx ⟨(r,x),y,rfl⟩)) t
  refine ⟨S,_,h,?_⟩
  intro t ht x hx
  exact (Clock.follows l c t x).trans (e (show (t,Clock.path l c t x) ∈ I ×ˢ Ω from
    ⟨ht,h.mem ht hx⟩))

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
