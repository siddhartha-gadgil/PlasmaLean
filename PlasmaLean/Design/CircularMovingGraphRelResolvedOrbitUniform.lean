/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitLorentz

/-! # A pathwise magnetic estimate uniform in the time of contact -/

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

/-- Labelled paths with the actual relativistic Lorentz identity.
At this stage there is no choice of the reference collar. -/
structure Free (y : SI.System W) (i : Fin 4) (z : Book) : Prop where
  limits : Icc (z first).1 (z last).1 ⊆ I
  travel_bound : ∀ s ∈ I, ‖particleMomentum z s‖ ≤ (y.u i).R
  moves : Motion y i z
  driven : Primitive (particleMomentum z) (particleForce y i z) (z first).1 (z last).1

theorem free (p : Controlled D y i R) (off : ∀ p : Space, y.ν i ‖p‖ = 0) :
    ∀ᵐ z ∂R, Free y i z := by
  filter_upwards [p.histories,p.motion,p.collisionless off] with z j m r
  obtain ⟨_,k,_,_,_,h,_⟩ := j
  have u (s : Stamp) : (z s).1 ∈ I := by
    rw [← k]
    exact (h _ s.property).1
  refine ⟨Icc_subset_Icc (u first).1 (u last).2,?_,m,r⟩
  intro s i
  have a := (h s i).2.2
  simpa only [particleMomentum,mem_closedBall,dist_zero_right] using a

/-- A bound imposed only on the portion of a path inside the collar. -/
def Cap (k : Collar B) (ℓ : ℝ) (z : Book) (P : ℝ) : Prop :=
  ∀ t ∈ Icc (z first).1 (z last).1, trace ℓ z t ∈ k.Ω → ‖particleMomentum z t‖ ≤ P

theorem Free.cap (h : Free y i z) (k : Collar B) (ℓ : ℝ) :
    Cap k ℓ z (y.u i).R := fun _ j _ => h.travel_bound _ (h.limits j)

variable {P : ℝ}

theorem Free.flight (h : Free y i z) (f : Aligned k y ℓ) (l : 0 < ℓ)
    (m : Cap k ℓ z P) (j : Icc a b ⊆ Icc (z first).1 (z last).1) :
    k.Flight ℓ (Collar.coupling i) P SI.light (trace ℓ z) (particleMomentum z)
      (particleVelocity i z) a b := by
  refine ⟨l,coupling_ne i,?_,fun _ _ _ => SI.speed_le _ _,fun t e => m t (j e),?_⟩
  · intro s e
    exact ((h.moves.velocity s (j e)).mono j).const_smul ℓ⁻¹
  exact fun _ _ e u _ v => path_derivative f h.moves h.driven (e.trans j) u v

def Collar.window (k : Collar B) (ℓ : ℝ) (i : Fin 4) (P : ℝ) :=
  k.width ℓ (Collar.coupling i) P SI.light 10

/-- The estimate is pathwise and holds at every active time preceding
any hit, including creation and the limiting points of return times. -/
theorem Free.before (h : Free y i z) (f : Aligned k y ℓ) (l : 0 < ℓ)
    (m : Cap k ℓ z P) (n : k.window ℓ i P < k.δ)
    (hit : k.Zero (trace ℓ z b)) (u : b ∈ Icc (z first).1 (z last).1) :
    MapsTo (trace ℓ z) (Icc (z first).1 b) (k.strip (k.window ℓ i P)) := by
  have g := h.flight f l m (Icc_subset_Icc le_rfl u.2)
  have t := h.limits (left_mem_Icc.mpr h.moves.ordered)
  exact g.contact (by linarith only [t.1,(h.limits u).2]) n hit

end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
