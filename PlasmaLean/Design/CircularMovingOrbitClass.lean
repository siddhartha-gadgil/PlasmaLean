/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitMultiply

/-! # Banach presentations of fields fixed off a compact set -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open Fields.QSRank AmbientShift
open CoilControl.Newtonian Newtonian.Smooth





open scoped fwdDiff



open scoped ContDiff


open scoped ShapeCoefficient


open AmbientShift


namespace Frequency

open BoundedContinuousFunction

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {K : Set Space}

/-- Bounded ambient coefficient fields with an arbitrary finite-dimensional target. -/
abbrev AmbientField (E : Type) [NormedAddCommGroup E] := BoundedContinuousFunction Space E

/-- A smooth coefficient that is constant outside the designated compact window. -/
structure FiniteField (K : Set Space) (n : ℕ) (f : AmbientField E) : Prop where
  smooth : ContDiff ℝ n (⇑f)
  fixed : ∃ c : E, ∀ x, x ∉ K → f x = c

private theorem field_fixed :
    Presented (fun f : AmbientField E => ∃ c : E, ∀ x, x ∉ K → f x = c) := by
  have h := Presented.matching (fun x : ↥(Kᶜ : Set Space) => evalCLM ℝ x.val : ↥(Kᶜ : Set Space) → AmbientField E →L[ℝ] E)
    (fun _ => ContinuousLinearMap.id ℝ E)
  simpa only [Subtype.forall,evalCLM_apply,ContinuousLinearMap.id_apply,mem_compl_iff] using h

private theorem field_graph :
    Presented (fun p : AmbientField E × AmbientField (Space →L[ℝ] E) =>
      ∀ x, HasFDerivAt (⇑p.1) (p.2 x) x) := by
  let V : Submodule ℝ (AmbientField E × AmbientField (Space →L[ℝ] E)) := {
    carrier := {p | ∀ x, HasFDerivAt (⇑p.1) (p.2 x) x}
    zero_mem' := fun x => hasFDerivAt_const (𝕜 := ℝ) (0 : E) x
    add_mem' := fun {_ _} a b x => (a x).add (b x)
    smul_mem' := fun a {_} b x => (b x).const_smul a }
  apply Presented.closed V
  apply IsSeqClosed.isClosed
  intro u p hu hp x
  have a := (continuous_fst.tendsto p).comp hp
  have b := (continuous_snd.tendsto p).comp hp
  exact hasFDerivAt_of_tendstoUniformly
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp b)
    (fun j y => hu j y) (fun y =>
      ((evalCLM ℝ y : AmbientField E →L[ℝ] E).continuous.tendsto _).comp a) x

/-- Iterated graph norm for spatial derivatives. -/
theorem field_presented (cp : IsCompact K) (n : ℕ) :
    Presented (FiniteField (E := E) K n) := by
  induction n generalizing E with
  | zero =>
    have e : FiniteField (E := E) K 0 = (fun f : AmbientField E =>
        ∃ c : E, ∀ x, x ∉ K → f x = c) := by
      funext f
      exact propext ⟨fun h => h.fixed,fun h =>
        ⟨by rw [Nat.cast_zero,contDiff_zero]; exact f.continuous,h⟩⟩
    rw [e]
    exact field_fixed
  | succ n ih =>
    let F := AmbientField E
    let G := AmbientField (Space →L[ℝ] E)
    have h := (field_graph.inter ((ih (E := Space →L[ℝ] E)).preimage
      (ContinuousLinearMap.snd ℝ F G))).image (ContinuousLinearMap.fst ℝ F G)
    have r := (field_fixed (E := E) (K := K)).inter h
    have e : FiniteField (E := E) K (n+1) = (fun f : AmbientField E =>
        (∃ c : E, ∀ x, x ∉ K → f x = c) ∧
        ∃ p : F × G, ((∀ x, HasFDerivAt (⇑p.1) (p.2 x) x) ∧
          FiniteField K n p.2) ∧ p.1 = f) := by
      funext f
      apply propext
      constructor
      · intro a
        obtain ⟨c,z⟩ := a.fixed
        have sm := a.smooth
        rw [Nat.cast_succ,contDiff_succ_iff_fderiv] at sm
        have off (x) (hx : x ∉ K) : fderiv ℝ (⇑f) x = 0 := by
          have e : ⇑f =ᶠ[𝓝 x] fun _ => c := by
            filter_upwards [cp.isClosed.isOpen_compl.mem_nhds hx] with y hy
            exact z y hy
          rw [e.fderiv_eq,fderiv_const_apply]
        obtain ⟨C,b⟩ := cp.exists_bound_of_continuousOn
          (f := fderiv ℝ (⇑f)) sm.2.2.continuous.continuousOn
        have bound (x) : ‖fderiv ℝ (⇑f) x‖ ≤ max C 0 := by
          by_cases hx : x ∈ K
          · exact (b x hx).trans (le_max_left _ _)
          rw [off x hx,norm_zero]; exact le_max_right _ _
        let g := ofNormedAddCommGroup _ sm.2.2.continuous _ bound
        exact ⟨a.fixed,(f,g),⟨fun x => (sm.1 x).hasFDerivAt,sm.2.2,0,off⟩,rfl⟩
      · rintro ⟨s,⟨u,v⟩,⟨d,g⟩,rfl⟩
        refine ⟨?_,s⟩
        rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
        exact ⟨fun x => (d x).differentiableAt,by simp,by
          rw [show fderiv ℝ (⇑u) = ⇑v from funext fun x => (d x).fderiv]
          exact g.smooth⟩
    rw [e]
    exact r
