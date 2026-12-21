/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularUniformCollarDefs

/-! # A common vacuum collar for a uniformly bounded family of extensions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Cauchy
open Fields

open Set Filter Topology Vacuum

open Metric Forms Real

variable {ι : Type*}

def UniformCollar (K : Plane → Space) (X : ι → Plane → Space) :=
  ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧ ∃ V : ι → Space → Space,
    (∀ i, VacuumField (thickening δ (range K)) (V i)) ∧
    (∀ p ∈ thickening δ (range K), ∀ i, ‖V i p‖ ≤ D ∧ ‖fderiv ℝ (V i) p‖ ≤ D) ∧ ∀ x i, V i (K x) = X i x

private theorem uniform_descent {R z : ℝ → ℝ → ℝ} (emb : EmbeddedTorus R z)
    (inj : InjectiveModPeriods R z) {X : ι → Plane → Space}
    (xa : ∀ i a u, X i (a+2*π,u) = X i (a,u)) (xu : ∀ i a u, X i (a,u+2*π) = X i (a,u))
    {B : ι → Space → Space} {x : Plane} (eq : ∀ᶠ y in 𝓝 x, ∀ i, B i (torusMap R z y) = X i y) :
    ∃ r : ℝ, 0 < r ∧ ∀ y, torusMap R z y ∈ ball (torusMap R z x) r →
      ∀ i, B i (torusMap R z y) = X i y := by
  let S := {y : Plane | ∀ i, B i (torusMap R z y) = X i y}
  have op : torusProj '' S ∈ 𝓝 (torusProj x) :=
    isOpenQuotientMap_torusProj.isOpenMap.image_mem_nhds eq
  have ind := (emb.periodicTorus.isClosedEmbedding_torusEmb inj).isInducing
  rw [ind.nhds_eq_comap,emb.periodicTorus.torusEmb_proj] at op
  obtain ⟨U,hu,sub⟩ := Filter.mem_comap.mp op
  obtain ⟨r,pr,small⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨r,pr,fun y hy i => ?_⟩
  have mem : torusProj y ∈ torusEmb R z ⁻¹' U := by
    rw [mem_preimage,emb.periodicTorus.torusEmb_proj]
    exact small hy
  obtain ⟨w,hw,ew⟩ := sub mem
  have e : torusMap R z w = torusMap R z y := by
    rw [← emb.periodicTorus.torusEmb_proj,← emb.periodicTorus.torusEmb_proj,ew]
  obtain ⟨m,n,mn⟩ := inj w y e
  have per : X i y = X i w := by
    rw [mn]
    exact periodic_add_int (fun p => by rcases p with ⟨a,u⟩; simpa using xa i a u)
      (fun p => by rcases p with ⟨a,u⟩; simpa using xu i a u) w m n
  rw [← e,per]
  exact hw i

theorem uniform_torus_collar {R z : ℝ → ℝ → ℝ} (emb : EmbeddedTorus R z)
    (inj : InjectiveModPeriods R z) {X : ι → Plane → Space}
    (xa : ∀ i a u, X i (a+2*π,u) = X i (a,u)) (xu : ∀ i a u, X i (a,u+2*π) = X i (a,u))
    (loc : ∀ x, UniformExtends (torusMap R z) X x) : UniformCollar (torusMap R z) X := by
  classical
  let K := torusMap R z
  have cover (x) : ∃ (r D : ℝ) (B : ι → Space → Space), 0 < r ∧
      (∀ i, VacuumField (ball (K x) r) (B i)) ∧ (∀ p ∈ ball (K x) r, ∀ i, ‖B i p‖ ≤ D ∧ ‖fderiv ℝ (B i) p‖ ≤ D) ∧
      ∀ y, K y ∈ ball (K x) r → ∀ i, B i (K y) = X i y := by
    obtain ⟨Ω,B,D,o,m,v,bd,eq⟩ := loc x
    obtain ⟨s,ps,sub⟩ := Metric.isOpen_iff.mp o _ m
    obtain ⟨t,pt,val⟩ := uniform_descent emb inj xa xu eq
    have small := (ball_subset_ball (min_le_left s t)).trans sub
    exact ⟨min s t,D,B,lt_min ps pt,fun i => (v i).mono isOpen_ball small,
      fun p hp => bd p (small hp),fun y hy => val y (ball_subset_ball (min_le_right s t) hy)⟩
  choose r D B pr v bd val using cover
  have ds : Differentiable ℝ K := emb.contDiff_torusMap.differentiable (by norm_num)
  let U := fun x => ball (K x) (r x/2)
  have half (i : ι) (x) : VacuumField (U x) (B x i) :=
    (v x i).mono isOpen_ball (ball_subset_ball (half_le_self (pr x).le))
  choose V vac e using fun i => glue (half i) (half_agree ds emb.immersion pr
    (fun x => v x i) (fun x y hy => val x y hy i))
  have sub : range K ⊆ ⋃ x, U x := by
    rintro _ ⟨x,rfl⟩
    exact mem_iUnion.mpr ⟨x,mem_ball_self (half_pos (pr x))⟩
  have cp : IsCompact (range K) := emb.periodicTorus.isCompact_range_torusMap
  obtain ⟨s,cov⟩ := cp.elim_finite_subcover U (fun _ => isOpen_ball) sub
  have op : IsOpen (⋃ x ∈ s, U x) := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  obtain ⟨δ,pδ,hδ⟩ := cp.exists_thickening_subset_open op cov
  refine ⟨δ,1 + ∑ x ∈ s, |D x|,pδ,by positivity,V,?_,?_,fun x i =>
    (e i x (mem_ball_self (half_pos (pr x)))).trans (val x x (mem_ball_self (pr x)) i)⟩
  · intro i
    apply (vac i).mono isOpen_thickening
    intro p hp
    obtain ⟨x,_,hx⟩ := mem_iUnion₂.mp (hδ hp)
    exact mem_iUnion.mpr ⟨x,hx⟩
  · intro p hp i
    obtain ⟨x,hx,mem⟩ := mem_iUnion₂.mp (hδ hp)
    have near : V i =ᶠ[𝓝 p] B x i := ((half i x).isOpen.eventually_mem mem).mono
      (fun _ h => e i x h)
    rw [near.eq_of_nhds,near.fderiv_eq]
    have le : |D x| ≤ ∑ y ∈ s, |D y| := Finset.single_le_sum (fun y _ => abs_nonneg (D y)) hx
    have ub := (le_abs_self _).trans (le.trans (le_add_of_nonneg_left zero_le_one))
    obtain ⟨a,b⟩ := bd x p (ball_subset_ball (half_le_self (pr x).le) mem) i
    exact ⟨a.trans ub,b.trans ub⟩

end PlasmaLean.Circular.Construction.Flow.Cauchy
