/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitContact

/-! # Recovering the collisionless Lorentz equation in a magnetic collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Classical Interval
namespace Orbit
open Gross.Tree.Kinetic
open Bath.Burn.Retain


variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {R : Measure Book}
variable {a b t r ℓ : ℝ} {B : Space → Space} {k : Collar B}

/-- All t are allowed because the measured representative is prescribed
on the protected region even outside the observation window. -/
def Aligned (k : Collar B) (y : SI.System W) (ℓ : ℝ) : Prop :=
  ∀ t x, ℓ⁻¹ • x ∈ k.Ω → y.E t x = 0 ∧ y.B t x = B (ℓ⁻¹ • x)

def trace (ℓ : ℝ) (z : Book) (t : ℝ) := ℓ⁻¹ • particlePosition z t

theorem coupling_ne (i : Fin 4) : Collar.coupling i ≠ 0 := by
  fin_cases i <;> norm_num [Collar.coupling,SI.charge,SI.light,Fusion.keV]

theorem force_eq (f : Aligned k y ℓ) (i : Fin 4) (p : trace ℓ z t ∈ k.Ω) :
    particleForce y i z t =
      Collar.coupling i • cross (particleVelocity i z t) (B (trace ℓ z t)) := by
  obtain ⟨u,v⟩ := f t _ p
  change Collar.coupling i • (y.E t (particlePosition z t) +
    cross (particleVelocity i z t) (y.B t (particlePosition z t))) = _
  rw [u,v,zero_add]
  rfl

theorem path_derivative (f : Aligned k y ℓ) (m : Motion y i z)
    (p : Primitive (particleMomentum z) (particleForce y i z) (z first).1 (z last).1)
    (sub : Icc a b ⊆ Icc (z first).1 (z last).1)
    (j : MapsTo (trace ℓ z) (Icc a b) k.Ω) (e : t ∈ Icc a b) :
    HasDerivWithinAt (particleMomentum z)
      (Collar.coupling i • cross (particleVelocity i z t) (B (trace ℓ z t))) (Icc a b) t := by
  have ab := e.1.trans e.2
  have cx : ContinuousOn (trace ℓ z) (Icc a b) := fun s h =>
    ((m.velocity s (sub h)).mono sub).continuousWithinAt.const_smul ℓ⁻¹
  have cp := continuous_cross.comp_continuousOn
    ((m.continuous.mono sub).prodMk (k.field.comp cx j))
  have cf : ContinuousOn (particleForce y i z) (Icc a b) :=
    (cp.const_smul (Collar.coupling i)).congr (fun _ h => force_eq f _ (j h))
  rw [← force_eq f _ (j e)]
  apply velocity_derivative ab cf _ e
  intro s h
  exact p.change _ _ (sub (left_mem_Icc.mpr ab)).1 h.1 (sub h).2

end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
