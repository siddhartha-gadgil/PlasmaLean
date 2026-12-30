/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalRegular
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
public import PlasmaLean.Design.CircularMovingGraphZeroExtend

/-! # Uniqueness of the plasma representatives with prescribed trace -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric

namespace TraceAudit

variable {i o : CurvedFace} {U V K L : Set Space} {F G H : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)}

open InnerProductSpace CircleAudit

/-- Apply the scalar maximum principle on a positive superlevel set.
This does not require that the interior of the closure be the original
open region. In particular it also works in a shell. -/
theorem vacuum_agree (cp : IsCompact (closure U)) (o : IsOpen U)
    (f : Continuous F) (g : Continuous G) (a : VacuumField U F) (b : VacuumField U G)
    (edge : EqOn F G (frontier U)) : EqOn F G U := by
  intro x hx
  apply sub_eq_zero.mp
  let v := F x - G x
  let h := (innerSL ℝ v) ∘ (F - G)
  have c : Continuous h := (innerSL ℝ v).continuous.comp (f.sub g)
  have hm : HarmonicOnNhd h U :=
    (a.harmonicOnNhd.sub b.harmonicOnNhd).comp_CLM _
  change v = 0
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  change h x = 0
  by_contra hn
  let ε := |h x| / 2
  have pe : 0 < ε := half_pos (abs_pos.mpr hn)
  have le : ε < |h x| := half_lt_self (abs_pos.mpr hn)
  let S := closure U ∩ {z | ε ≤ |h z|}
  have sc : IsCompact S := cp.inter_right (isClosed_le continuous_const c.abs)
  have su : S ⊆ U := by
    intro z hz
    by_contra he
    have bd := edge (show z ∈ frontier U from ⟨hz.1,fun t => he (interior_subset t)⟩)
    have ez : h z = 0 := by simp only [h,Function.comp_apply,Pi.sub_apply,bd,sub_self,map_zero]
    have zl : ε ≤ |h z| := hz.2
    rw [ez,abs_zero] at zl
    exact pe.not_ge zl
  have small : ∀ ⦃z : Space⦄, z ∈ frontier S → |h z| ≤ ε := by
    intro z hz
    by_contra! hbig
    have az := su (sc.isClosed.closure_subset hz.1)
    apply hz.2
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [o.mem_nhds az, (isOpen_lt continuous_const c.abs).mem_nhds hbig]
      with t tU tb
    exact ⟨subset_closure tU,le_of_lt tb⟩
  exact le.not_ge (TauCeti.abs_le_of_harmonicOnNhd_of_abs_le_frontier sc c.continuousOn
    (fun _ m => hm _ (su (interior_subset m))) small ⟨subset_closure hx,le.le⟩)

variable [CompactSpace ↥K] {μ l p q : ℝ} {O : Set Space}
    {h : X K} {d : Data i o h} {w : Parameter K}
    {Φ Ψ : Space ≃ₜ Space} {P Q R S : Space → Space}

/-- For fixed parameters the lift is unique. The two representatives
are unique on the physical open cells, where their derivatives are
therefore also uniquely determined. -/
theorem Data.Solution.agree (a : d.Solution D l w Φ P Q)
    (b : d.Solution D l w Ψ R S) (r : ReferenceStack i o l μ p q U V O) :
    Φ = Ψ ∧ EqOn P R (Φ '' core i.R i.z) ∧
      EqOn Q S (interior (Φ '' (core o.R o.z \ core i.R i.z))) := by
  obtain ⟨e,_,inc,c,d₁,v,t,_,_,α,β,γ,_⟩ := a
  obtain ⟨e',_,_,c',d₂,v',t',_,_,α',β',γ',_⟩ := b
  have eq : Φ = Ψ := Homeomorph.ext fun y => (e y).trans (e' y).symm
  subst Ψ
  have co : IsCompact (closure (Φ '' core o.R o.z)) :=
    (isCompact_iff_compactSpace.mpr inferInstance : IsCompact K).of_isClosed_subset
      isClosed_closure (inc.trans interior_subset)
  refine ⟨rfl,vacuum_agree (co.of_isClosed_subset isClosed_closure
    (closure_mono (image_mono r.dom.nested))) v.isOpen c.continuous c'.continuous v v' ?_,
    vacuum_agree (co.of_isClosed_subset isClosed_closure
      (closure_mono (interior_subset.trans (image_mono sdiff_subset))))
        isOpen_interior d₁.continuous d₂.continuous t t' ?_⟩
  · rw [← Φ.image_frontier]
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,rfl⟩ := frontier_core r.oi hy
    exact (α z).trans (α' z).symm
  · intro y hy
    have m := frontier_interior_subset hy
    rw [← Φ.image_frontier] at m
    obtain ⟨a,ha,rfl⟩ := m
    rcases frontier_shell r.oi r.oo ha with z | z
    · obtain ⟨z,rfl⟩ := z
      exact (β z).trans (β' z).symm
    · obtain ⟨z,rfl⟩ := z
      exact (γ z).trans (γ' z).symm

/-- The compact-set estimate applies to every choice of the representatives
at the given parameters. In particular the representatives can be selected
before the compact set or accuracy is specified. -/
theorem Data.Solution.transfer (a : d.Solution D l w Φ P Q)
    (b : d.Solution D l w Ψ R S) (r : ReferenceStack i o l μ p q U V O)
    {M : Set Space} {ε : ℝ} (inM : M ⊆ Φ '' core i.R i.z)
    (est : ∀ y ∈ M, ‖P y - (l • i.X) y‖ < ε ∧
      ‖fderiv ℝ P y - fderiv ℝ (l • i.X) y‖ < ε) :
    M ⊆ Ψ '' core i.R i.z ∧ ∀ y ∈ M, ‖R y - (l • i.X) y‖ < ε ∧
      ‖fderiv ℝ R y - fderiv ℝ (l • i.X) y‖ < ε := by
  obtain ⟨e,eq,_⟩ := a.agree b r
  subst Ψ
  refine ⟨inM,?_⟩
  intro y hy
  have eg : P =ᶠ[𝓝 y] R := Filter.mem_of_superset ((Φ.isOpenMap _ r.dom.oi).mem_nhds (inM hy)) (fun _ m => eq m)
  rw [← eg.self_of_nhds,← (eg.fderiv (𝕜 := ℝ)).self_of_nhds]
  exact est y hy

end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
