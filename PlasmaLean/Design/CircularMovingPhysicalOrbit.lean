/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingMagneticRepresentation
public import PlasmaLean.Design.CircularMovingOrbitBilinear
public import PlasmaLean.Design.CircularMovingOrbitShape

/-! # Uniform angular derivative estimates for the full pressure energy -/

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


theorem OrbitEstimate.flip {f : (Bool × FaceMode) → (Bool × FaceMode) → ℝ → ℝ}
    (h : OrbitEstimate f) : OrbitEstimate (fun k l => f l k) := by
  refine ⟨fun k l => h.smooth l k,?_⟩
  intro n
  obtain ⟨C,p,b⟩ := h.bound n
  exact ⟨C,p,fun k l => by rw [mul_comm (Real.sqrt _)]; exact b l k⟩

/-- The harmonic and surface terms obey the same weight bound to every order. -/
theorem physical_orbit (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    {s : ℕ} (hs : 4 ≤ s)
    (shape : ∀ x : SurfacePair, ShapeDerivative i o (synthesis s x.1) (synthesis s x.2))
    (e : Plane) (w : FaceMode → ℤ) (hw : ∀ k, angularRate k e = -(w k : ℝ)) :
    OrbitEstimate (fun k l => orbitEntry (entry shape k.1 l.1) w k.2 l.2) := by
  obtain ⟨a,h⟩ := orbit_shape hs e shape
  obtain ⟨A,ha⟩ := orbit_bilinear i o oi oo axis ci co nest hs shape
  have m := magnetic_estimate i o oi oo axis ci co nest s e a
  apply ((m.flip.add (orbitMass_estimate i s false e)).add (orbitMass_estimate o s true e)).congr
  intro k l
  exact Eventually.of_forall fun t => (h k l t).trans (moved_entry e shape A ha w hw k l t)

/-- The Cartesian equilibrium theorem needs only these two angular directions. -/
theorem angular_bounds (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    {s : ℕ} (hs : 4 ≤ s)
    (shape : ∀ x : SurfacePair, ShapeDerivative i o (synthesis s x.1) (synthesis s x.2)) (n : ℕ) :
    ∃ M : ℝ, (∀ b c, OrbitBound (entry shape b c) Prod.fst n M) ∧
      ∀ b c, OrbitBound (entry shape b c) Prod.snd n M := by
  obtain ⟨C,_,x⟩ := (physical_orbit i o oi oo axis ci co nest hs shape (-1,0)
    Prod.fst (by intro k; simp [angularRate])).bound n
  obtain ⟨D,_,y⟩ := (physical_orbit i o oi oo axis ci co nest hs shape (0,-1)
    Prod.snd (by intro k; simp [angularRate])).bound n
  refine ⟨max C D,?_,?_⟩
  · intro b c k l
    exact (x (b,k) (c,l)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity))
  · intro b c k l
    exact (y (b,k) (c,l)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity))

end Frequency
end Persist
end PlasmaLean.Circular.Construction.Flow
