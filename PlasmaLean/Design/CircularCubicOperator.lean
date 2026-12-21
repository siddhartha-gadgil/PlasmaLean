/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularCubicMap
public import PlasmaLean.Design.CircularSemisimple

/-! # The cubic homological operator of the magnetic return -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

private def polynomial : (Plane × Plane × Plane × Plane) →ₗ[ℝ] (Plane → Plane) where
  toFun w z := z.1^3 • w.1 + (z.1^2*z.2) • w.2.1 + (z.1*z.2^2) • w.2.2.1 + z.2^3 • w.2.2.2
  map_add' := by
    intro u v
    funext z
    simp only [Pi.add_apply,Prod.fst_add,Prod.snd_add]
    module
  map_smul' := by
    intro a u
    funext z
    simp only [RingHom.id_apply,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd]
    module

private theorem range_iff {F : Plane → Plane} :
    F ∈ LinearMap.range polynomial ↔ CubicMap F := by
  constructor
  · rintro ⟨⟨a,b,c,d⟩,rfl⟩
    exact ⟨a,b,c,d,fun _ => rfl⟩
  · rintro ⟨a,b,c,d,h⟩
    exact ⟨(a,b,c,d),(funext h).symm⟩

private theorem linear_pair (z : Plane) :
    monodromy z = z.1 • monodromy (1,0) + z.2 • monodromy (0,1) := by
  rw [← monodromy_smul,← monodromy_smul,← monodromy_add]
  simp

private theorem pre {F : Plane → Plane} (h : CubicMap F) :
    CubicMap (fun z => F (monodromy z)) := by
  obtain ⟨a,b,c,d,h⟩ := h
  let u := monodromy (1,0)
  let v := monodromy (0,1)
  refine ⟨F u,
    (3*u.1^2*v.1) • a + (u.1^2*v.2+2*u.1*v.1*u.2) • b +
    (v.1*u.2^2+2*u.1*u.2*v.2) • c + (3*u.2^2*v.2) • d,
    (3*v.1^2*u.1) • a + (v.1^2*u.2+2*v.1*u.1*v.2) • b +
    (u.1*v.2^2+2*v.1*v.2*u.2) • c + (3*v.2^2*u.2) • d,F v,?_⟩
  intro z
  dsimp only
  rw [h,h u,h v,linear_pair z]
  unfold u v
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  module

private theorem post {F : Plane → Plane} (h : CubicMap F) :
    CubicMap (fun z => monodromy (F z)) := by
  obtain ⟨a,b,c,d,h⟩ := h
  refine ⟨monodromy a,monodromy b,monodromy c,monodromy d,fun z => ?_⟩
  dsimp only
  rw [h]
  simp only [monodromy_smul,monodromy_add]

private def commutator : (LinearMap.range polynomial) →ₗ[ℝ] (LinearMap.range polynomial) where
  toFun F := ⟨fun z => F.val (monodromy z) - monodromy (F.val z),
    range_iff.mpr ((pre (range_iff.mp F.property)).sub (post (range_iff.mp F.property)))⟩
  map_add' := by
    intro F G
    apply Subtype.ext
    funext z
    change (F.val (monodromy z) + G.val (monodromy z)) - monodromy (F.val z + G.val z) = _
    rw [monodromy_add]
    exact sub_add_sub_comm _ _ _ _ |>.symm
  map_smul' := by
    intro a F
    apply Subtype.ext
    funext z
    change a • F.val (monodromy z) - monodromy (a • F.val z) = a • (_ - _)
    rw [monodromy_smul,smul_sub]

private theorem split_range {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (T : E →ₗ[ℝ] E) (h : ∀ x, T (T x) = 0 → T x = 0) (x : E) :
    ∃ y, T (x + T y) = 0 := by
  let S : LinearMap.range T →ₗ[ℝ] LinearMap.range T :=
    T.rangeRestrict.comp (LinearMap.range T).subtype
  have inj : Function.Injective S := by
    apply (injective_iff_map_eq_zero S).mpr
    rintro ⟨_,y,rfl⟩ hy
    exact Subtype.ext (h y (congrArg Subtype.val hy))
  obtain ⟨⟨_,y,rfl⟩,hy⟩ := (LinearMap.injective_iff_surjective.mp inj) (T.rangeRestrict x)
  have e : T (T y) = T x := congrArg Subtype.val hy
  exact ⟨-y,by rw [map_add,map_neg,map_neg,e,add_neg_cancel]⟩

/-- The commutator has no nonzero vector in both its range and its
kernel. Therefore every cubic can be corrected to commute with the turn. -/
theorem cubic_split {C : Plane → Plane} (hc : CubicMap C) :
    ∃ H D : Plane → Plane, CubicMap H ∧ CubicMap D ∧
      (∀ z, D z = C z + (H (monodromy z) - monodromy (H z))) ∧
      ∀ z, D (monodromy z) = monodromy (D z) := by
  have ker (x : LinearMap.range polynomial) (h : commutator (commutator x) = 0) :
      commutator x = 0 := by
    apply Subtype.ext
    apply semisimple x.val _ (range_iff.mp x.property).cont (fun _ => rfl)
    intro z
    exact sub_eq_zero.mp (congrFun (congrArg Subtype.val h) z)
  let c : LinearMap.range polynomial := ⟨C,range_iff.mpr hc⟩
  obtain ⟨y,hy⟩ := split_range commutator ker c
  exact ⟨y.val,(c + commutator y).val,range_iff.mp y.property,
    range_iff.mp (c + commutator y).property,fun _ => rfl,
    fun z => sub_eq_zero.mp (congrFun (congrArg Subtype.val hy) z)⟩

end PlasmaLean.Circular.Construction.Flow
