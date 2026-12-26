/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingEntryDecay
public import PlasmaLean.Design.CircularMovingOrbitMass

/-! # Real rotating modes as physical translated displacements -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency
open Real CoilControl CoilControl.SmoothBoundary

/-- A negative translation of the trace has positive sine coefficient. -/
def moved (s : ℕ) (e : Plane) (k : Bool × FaceMode) (t : ℝ) : SurfacePair :=
  Real.cos (angularRate k.2 e*t) • atom s k.1 k.2 +
    Real.sin (angularRate k.2 e*t) • atom s k.1 (-k.2)

variable {s : ℕ} {i o : CurvedFace}

theorem moved_height (hs : 4 ≤ s) (e : Plane) (k : Bool × FaceMode) (t : ℝ) (side : Bool) :
    synthesis s (if side then (moved s e k t).2 else (moved s e k t).1) =
      fun q => atomHeight s side k (q-t • e) := by
  funext q
  change evaluate hs q _ = _
  cases side <;>
    simp only [atomHeight,moved,Bool.false_eq_true,ite_true,ite_false,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,map_add,map_smul,smul_eq_mul,evaluate_apply]
  · simpa only [neg_smul,← sub_eq_add_neg,mul_neg,cos_neg,sin_neg,neg_mul,sub_neg_eq_add]
      using (atom_fst_translate s k.1 k.2 q e (-t)).symm
  · simpa only [neg_smul,← sub_eq_add_neg,mul_neg,cos_neg,sin_neg,neg_mul,sub_neg_eq_add]
      using (atom_snd_translate s k.1 k.2 q e (-t)).symm

private theorem reindex {I : Type} {h k g l : I → Plane → ℝ}
    (a : ∀ j, ShapeDerivative i o (h j) (k j)) (hg : h = g) (kl : k = l) :
    ∃ b : ∀ j, ShapeDerivative i o (g j) (l j),
      ∀ j m, totalEnergy (b j) (b m) = totalEnergy (a j) (a m) := by
  subst g l
  exact ⟨a,fun _ _ => rfl⟩

theorem orbit_shape (hs : 4 ≤ s) (e : Plane)
    (shape : ∀ x : SurfacePair, ShapeDerivative i o (synthesis s x.1) (synthesis s x.2)) :
    ∃ a : ∀ (k : Bool × FaceMode) (t : ℝ),
      ShapeDerivative i o (fun q => atomHeight s false k (q-t • e))
        (fun q => atomHeight s true k (q-t • e)),
      ∀ k l t, totalEnergy (a k t) (a l t) =
        totalEnergy (shape (moved s e k t)) (shape (moved s e l t)) := by
  have aux (t : ℝ) := reindex (fun k => shape (moved s e k t))
    (funext fun k => moved_height hs e k t false)
    (funext fun k => moved_height hs e k t true)
  choose b hb using aux
  exact ⟨fun k t => b t k,fun k l t => hb t k l⟩

theorem moved_entry (e : Plane)
    (shape : ∀ x : SurfacePair, ShapeDerivative i o (synthesis s x.1) (synthesis s x.2))
    (A : SurfacePair →ₗ[ℝ] SurfacePair →ₗ[ℝ] ℝ)
    (ha : ∀ x y, A x y = totalEnergy (shape x) (shape y))
    (w : FaceMode → ℤ) (hw : ∀ k, angularRate k e = -(w k : ℝ))
    (k l : Bool × FaceMode) (t : ℝ) :
    totalEnergy (shape (moved s e k t)) (shape (moved s e l t)) =
      orbitEntry (entry shape k.1 l.1) w k.2 l.2 t := by
  simp only [orbitEntry,entry,turn,← ha,moved,hw,neg_mul,cos_neg,sin_neg,map_add,map_smul,
    LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

end PlasmaLean.Circular.Construction.Flow.Persist.Frequency
