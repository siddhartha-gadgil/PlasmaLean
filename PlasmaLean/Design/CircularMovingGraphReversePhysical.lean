/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphReverseFlip
public import PlasmaLean.Design.CircularMovingGraphFlightBound

/-! # Reversed Lorentz flights in physical coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Liouville
open Set MeasureTheory Lorentz Fields Construction.Flow.Persist

variable {φ : ℝ → Phase → Phase} {k : ℝ} {G : Vec3 → Vec3}

def reversed (φ : ℝ → Phase → Phase) (t : ℝ) (z : Phase) : Phase :=
  flipVelocity (φ (-t) (flipVelocity z))

theorem reverse_generator (k : ℝ) (G : Vec3 → Vec3) (z : Phase) :
    flipVelocity (-lorentz k G z) = lorentz (-k) G (flipVelocity z) := by
  funext i
  fin_cases i <;> simp [lorentz,flipVelocity] <;> ring

/-- Conjugation by velocity reversal turns negative time into a positive-time
flight of opposite charge, with unchanged radial phase law. -/
theorem ReversibleFlow.reversed_flow (f : ReversibleFlow k G φ) :
    ReversibleFlow (-k) G (reversed φ) := by
  refine ⟨fun x => by simp [reversed,f.start],?_,?_,?_,?_,?_⟩
  · intro x t
    have d : HasDerivAt (fun u => φ (-u) (flipVelocity x))
        (-lorentz k G (φ (-t) (flipVelocity x))) t := by
      simpa [Function.comp_def] using
        (f.ode (flipVelocity x) (-t)).scomp t ((hasDerivAt_id' t).neg)
    unfold reversed
    rw [← reverse_generator]
    exact flipLinear.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t d
  · exact flip_continuous.comp (f.joint.comp
      (continuous_fst.neg.prodMk (flip_continuous.comp continuous_snd)))
  · intro t x
    unfold reversed
    rw [flip_flip,f.inverse,flip_flip]
  · intro t x
    simp [reversed,f.speed]
  · intro t w hw
    exact (flip_preserves hw).comp ((f.preserves (-t) hw).comp (flip_preserves hw))

def forwardRun (φ : ℝ → Phase → Phase) : Flights.Run :=
  fun x u t => WithLp.toLp 2 (position (φ t (phase x u)))

def backwardRun (φ : ℝ → Phase → Phase) : Flights.Run :=
  fun x u t => WithLp.toLp 2 (position (φ (-t) (phase x (-u))))

theorem velocity_norm_sq (z : Phase) :
    ‖(WithLp.toLp 2 (velocity z) : Space)‖^2 = speedSq z := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_three,speedSq,velocity,pow_two]

variable {B F : Space → Space} {K : Set Space}

theorem ReversibleFlow.forward_physical (f : ReversibleFlow k (cartField F) φ)
    (eq : EqOn F B K) : Flights.Physical (forwardRun φ) B K k := by
  let e : Vec3 ≃L[ℝ] Space := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  intro x u
  let z := phase x u
  refine ⟨fun t => WithLp.toLp 2 (velocity (φ t z)),by simp [forwardRun,f.start],
    by simp [f.start,z],?_,?_,?_⟩
  · intro t
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [velocity_norm_sq,f.speed,← velocity_norm_sq]
    simp [z]
  · intro t
    exact e.hasFDerivAt.comp_hasDerivAt t (projected (x := fun r => φ r z) (f.ode z t)).1
  · intro t ht
    rw [← eq ht]
    exact e.hasFDerivAt.comp_hasDerivAt t (projected (x := fun r => φ r z) (f.ode z t)).2

theorem ReversibleFlow.physical (f : ReversibleFlow k (cartField F) φ)
    (eq : EqOn F B K) : Flights.Physical (backwardRun φ) B K (-k) :=
  f.reversed_flow.forward_physical eq

end PlasmaLean.Circular.Liouville
