/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphFlightPrefix
public import PlasmaLean.Design.CircularMovingGraphReversePhysical

/-! # Backward loss recursion for fair velocity reversals -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation


namespace Persist
open Metric



namespace Flights
open scoped RealInnerProductSpace Classical





open Liouville
abbrev loc (z : Phase) : Space := WithLp.toLp 2 (Liouville.position z)
abbrev vel (z : Phase) : Space := WithLp.toLp 2 (Liouville.velocity z)

variable {φ : ℝ → Phase → Phase} {U : Set Space} {h : ℝ}

def clearLeg (φ : ℝ → Phase → Phase) (U : Set Space) (t : ℝ) :=
  {z : Phase | ∀ s ∈ Icc 0 t, loc (φ (-s) z) ∈ U}

def missed (φ : ℝ → Phase → Phase) (U : Set Space) (t : ℝ)
    (p : Phase → ℝ) (z : Phase) : ℝ :=
  if z ∈ clearLeg φ U t then p (φ (-t) z) else 1

def turns (φ : ℝ → Phase → Phase) (U : Set Space) (h : ℝ) : ℕ → Phase → ℝ
  | 0 => fun _ => 0
  | n+1 => fun z => (missed φ U h (turns φ U h n) z +
      missed φ U h (turns φ U h n) (flipVelocity z))/2

def deficit (φ : ℝ → Phase → Phase) (U : Set Space) (h : ℝ) (n : ℕ) (t : ℝ) :=
  missed φ U t (turns φ U h n)

theorem clear_open (joint : Continuous (Function.uncurry φ)) (op : IsOpen U)
    (t : ℝ) : IsOpen (clearLeg φ U t) := by
  let : CompactSpace (Icc 0 t) := isCompact_iff_compactSpace.mp isCompact_Icc
  have cl : Continuous loc := by
    unfold loc Liouville.position
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> exact continuous_apply _
  have c : Continuous (fun p : Phase × Icc 0 t => loc (φ (-p.2.val) p.1)) :=
    cl.comp (joint.comp ((continuous_subtypeVal.comp continuous_snd).neg.prodMk continuous_fst))
  have m := isClosedMap_fst_of_compactSpace _ (op.isClosed_compl.preimage c)
  convert m.isOpen_compl using 1
  ext z
  simp [clearLeg,mem_image,Prod.exists]

theorem deficit_measurable (joint : Continuous (Function.uncurry φ)) (op : IsOpen U)
    (h : ℝ) (n : ℕ) (t : ℝ) : Measurable (deficit φ U h n t) := by
  have step (s : ℝ) {p : Phase → ℝ} (m : Measurable p) : Measurable (missed φ U s p) :=
    Measurable.ite (clear_open joint op s).measurableSet
      (m.comp (joint.comp (continuous_const.prodMk continuous_id)).measurable) measurable_const
  apply step
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have f : Measurable flipVelocity := flipLinear.continuous_of_finiteDimensional.measurable
    exact ((step h ih).add ((step h ih).comp f)).div_const _

variable {G : Vec3 → Vec3} {k : ℝ}

theorem vel_flow (f : ReversibleFlow k G φ) (t : ℝ) (z : Phase) :
    ‖vel (φ t z)‖ = ‖vel z‖ := by
  have e : ‖vel (φ t z)‖^2 = ‖vel z‖^2 := by
    unfold vel
    rw [velocity_norm_sq,f.speed,velocity_norm_sq]
  nlinarith [norm_nonneg (vel z),norm_nonneg (vel (φ t z))]

theorem turns_risk (f : ReversibleFlow k G φ) (U : Set Space) (h : ℝ)
    (n : ℕ) (z : Phase) :
    Risk (backwardRun φ) U ‖vel z‖ h n (loc z) (turns φ U h n z) := by
  induction n generalizing z with
  | zero => exact .done _
  | succ n ih =>
    have l := ih (φ (-h) z)
    have r := ih (φ (-h) (flipVelocity z))
    rw [vel_flow f] at l
    rw [vel_flow f,show vel (flipVelocity z) = -vel z by
      unfold vel; rw [velocity_flip]; rfl,norm_neg] at r
    have a : backwardRun φ (loc z) (-vel z) = fun t => loc (φ (-t) z) := by
      unfold backwardRun; simp [loc,vel]
    have b : backwardRun φ (loc z) (- -vel z) = fun t => loc (φ (-t) (flipVelocity z)) := by
      have eq : Liouville.phase (loc z) (-vel z) = flipVelocity z := by
        rw [← flip_phase]; simp [loc,vel]
      unfold backwardRun
      simp only [neg_neg,eq]
    rw [← show backwardRun φ (loc z) (-vel z) h = loc (φ (-h) z) by rw [a] ] at l
    rw [← show backwardRun φ (loc z) (- -vel z) h = loc (φ (-h) (flipVelocity z)) by
      rw [b] ] at r
    have e := Risk.turn (norm_neg (vel z)) l r
    rw [a,b] at e
    exact e

theorem deficit_probability (f : ReversibleFlow k G φ) (U : Set Space) (h : ℝ)
    (n : ℕ) (t : ℝ) (z : Phase) : deficit φ U h n t z ∈ Icc (0:ℝ) 1 := by
  unfold deficit missed
  split
  · exact (turns_risk f U h n _).probability
  · exact ⟨zero_le_one,le_rfl⟩

theorem deficit_risk (f : ReversibleFlow k G φ) (U : Set Space) (h : ℝ)
    (n : ℕ) (t : ℝ) (x u : Space) :
    ∃ p, Risk (backwardRun φ) U ‖-u‖ h n (backwardRun φ x (-u) t) p ∧
      deficit φ U h n t (Liouville.phase x u) = leg (backwardRun φ) U x (-u) t p := by
  have r := turns_risk f U h n (φ (-t) (Liouville.phase x u))
  rw [vel_flow f] at r
  simp only [vel,velocity_phase] at r
  refine ⟨turns φ U h n (φ (-t) (Liouville.phase x u)),?_,?_⟩
  · simp only [backwardRun,norm_neg,neg_neg]
    exact r
  · simp only [deficit,missed,clearLeg,mem_ofPred_eq,loc,leg,backwardRun,neg_neg]
    rfl

end Flights
end Persist
end PlasmaLean.Circular.Construction.Flow
