/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularCoordinateChange
public import PlasmaLean.Design.CircularQuadraticCentralizer

/-! # The quadratic homological equation for the one-turn map -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

private abbrev Data := Plane × Plane × Plane

private def readout : (Plane → Plane) →ₗ[ℝ] Data where
  toFun Q := (Q (1,0), Q (1,1), Q (0,1))
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private def interpolate : Data →ₗ[ℝ] (Plane → Plane) where
  toFun w z := z.1^2 • w.1 + (z.1*z.2) • (w.2.1 - w.1 - w.2.2) + z.2^2 • w.2.2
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

private theorem read_interpolate (w : Data) : readout (interpolate w) = w := by
  simp [readout,interpolate]
  abel_nf

private theorem quad_iff (Q : Plane → Plane) :
    QuadraticMap Q ↔ Q = interpolate (readout Q) :=
  ⟨fun h => funext h, fun h z => congrFun h z⟩

private def homological : (Plane → Plane) →ₗ[ℝ] (Plane → Plane) where
  toFun Q z := monodromy (Q z) - Q (monodromy z)
  map_add' := by
    intro Q R
    funext z
    simp only [Pi.add_apply,monodromy_add]
    abel_nf
  map_smul' := by
    intro a Q
    funext z
    simp only [RingHom.id_apply,Pi.smul_apply,monodromy_smul,smul_sub]

private theorem homological_quad {Q : Plane → Plane} (hq : QuadraticMap Q) :
    QuadraticMap (homological Q) := by
  intro z
  have e : monodromy z = z.1 • monodromy (1,0) + z.2 • monodromy (0,1) := by
    rw [← monodromy_smul,← monodromy_smul,← monodromy_add]
    simp
  have b : monodromy (1,1) = monodromy (1,0) + monodromy (0,1) := by
    rw [← monodromy_add]
    simp
  have sub (x y : Plane) : monodromy (x-y) = monodromy x - monodromy y := by
    simpa [sub_eq_add_neg] using (monodromy_add x ((-1:ℝ) • y)).trans
      (congrArg (monodromy x + ·) (monodromy_smul (-1) y))
  change monodromy (Q z) - Q (monodromy z) = _
  simp only [homological,LinearMap.coe_mk,AddHom.coe_mk]
  rw [hq z,hq (monodromy z),hq (monodromy (1,0)),hq (monodromy (1,1)),
      hq (monodromy (0,1)),e,b]
  simp only [monodromy_add,monodromy_smul,sub,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  module

/-- Every quadratic term can be removed by a quadratic change at the
level of the homological equation. Its six-dimensional operator is onto
because the quadratic centralizer is trivial. -/
theorem quadratic_inverse {W : Plane → Plane} (hw : QuadraticMap W) :
    ∃ Q, QuadraticMap Q ∧ ∀ z, monodromy (Q z) - Q (monodromy z) = W z := by
  let L := readout.comp (homological.comp interpolate)
  have q (w : Data) : QuadraticMap (interpolate w) :=
    (quad_iff _).mpr (by rw [read_interpolate])
  have eq (w : Data) : homological (interpolate w) = interpolate (L w) :=
    (quad_iff _).mp (homological_quad (q w))
  have inj : Function.Injective L := by
    intro u v huv
    have zero : homological (interpolate (u-v)) = 0 := by
      rw [eq,map_sub,huv,sub_self,map_zero]
    have h0 := quadratic_centralizer _ (q (u-v))
      (fun z => (sub_eq_zero.mp (congrFun zero z)).symm)
    have h := congrArg readout h0
    rw [read_interpolate,map_zero] at h
    exact sub_eq_zero.mp h
  obtain ⟨w,hw'⟩ := (LinearMap.injective_iff_surjective.mp inj) (readout W)
  refine ⟨interpolate w,q w,?_⟩
  have equal := (eq w).trans ((congrArg interpolate hw').trans ((quad_iff W).mp hw).symm)
  exact fun z => congrFun equal z

end PlasmaLean.Circular.Construction.Flow
