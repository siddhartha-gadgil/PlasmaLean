/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPolynomialUpper
public import PlasmaLean.Design.CircularMovingCartesianEquilibrium

/-! # Energy bounds for single surface displacements -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

open CurvedFace

open CoilControl.SmoothBoundary

open scoped ContDiff


open Frequency CoilControl PhaseData


namespace Frequency


theorem real_upper (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset FaceMode), (∀ k ∈ S, -k ∈ S) →
      ∀ (z : TwoFaces S → ℝ) (h k : Label) (v : ShapeDerivative i o h k),
      h = realPoly S (onFace z false) → k = realPoly S (onFace z true) →
      totalEnergy v v ≤ C * (∑ j, R (tag S j) 0 * z j ^ 2) := by
  obtain ⟨C,pC,hC⟩ := polynomial_upper i o oi oo axis ci co nest
  refine ⟨C,pC,?_⟩
  intro S sym z h k v eh ek
  subst h k
  have t := hC S S _ _ _ _ v (realPoly_eq sym _) (realPoly_eq sym _)
  rw [real_modeMass sym,real_modeMass sym] at t
  simp only [tag,fold_zero]
  rw [sum_faces z (fun q x => R q 0 * x ^ 2)]
  exact t

/-- One physical real mode on just one of the two boundaries. -/
def atom (s : ℕ) (b : Bool) (k : FaceMode) : SurfacePair :=
  separate (lp.single 2 (b,k) (R k 0 ^ s))

theorem pairBuild_single (s n : ℕ) (j : TwoFaces (square n)) :
    pairBuild s n (Pi.single j 1) = atom s j.1 j.2.val := by
  change separate (build s _ _) = separate _
  apply congrArg separate
  ext ⟨b,k⟩
  rw [build_apply,lp.coeFn_single]
  obtain ⟨c,l,h⟩ := j
  by_cases hk : k ∈ square n
  · by_cases e : b = c ∧ k = l
    · obtain ⟨rfl,rfl⟩ := e
      simp [onFace,hk]
    · simp [onFace,hk,e]
  · have ne : k ≠ l := by rintro rfl; contradiction
    simp [onFace,hk,ne]

/-- Uniform first-order growth of the energy, independent of the trial cutoff. -/
theorem atom_upper (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (b : Bool) (k : FaceMode)
      (v : ShapeDerivative i o (synthesis s (atom s b k).1) (synthesis s (atom s b k).2)),
      totalEnergy v v ≤ C * R k 0 := by
  obtain ⟨C,pC,bd⟩ := real_upper i o oi oo axis ci co nest
  refine ⟨C,pC,?_⟩
  intro s b k v
  obtain ⟨n,hn⟩ := mem_square k
  let j : TwoFaces (square n) := (b,⟨k,hn⟩)
  have e : pairBuild s n (Pi.single j 1) = atom s b k := pairBuild_single s n j
  have t := bd (square n) (square_symm n) (Pi.single j 1) _ _ v
    (by rw [← e]; exact height_build s (square_symm n) _ false)
    (by rw [← e]; exact height_build s (square_symm n) _ true)
  simpa [Pi.single_apply,tag,fold_zero,j] using t

end Frequency
end Persist
end PlasmaLean.Circular.Construction.Flow
