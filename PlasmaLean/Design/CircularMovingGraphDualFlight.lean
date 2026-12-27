/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphReverseFlip

/-! # Duality for stopped Lorentz flights with fair velocity reversal -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Liouville

open Set MeasureTheory Lorentz Fields
open scoped Classical

variable {B : Vec3 → Vec3} {φ : ℝ → Phase → Phase} {k : ℝ}
  {U : Set Space} {w : ℝ → ENNReal} {g f : Phase → ENNReal}

/-- At a turn, keep or reverse the velocity with equal probabilities. -/
def fairFlip (f : Phase → ENNReal) (z : Phase) : ENNReal :=
  (2 : ENNReal)⁻¹ * (f z + f (flipVelocity z))

theorem measurable_fairFlip (hf : Measurable f) : Measurable (fairFlip f) :=
  measurable_const.mul (hf.add (hf.comp flip_continuous.measurable))

theorem dual_flip (hw : Measurable w) (hg : Measurable g) (hf : Measurable f) :
    (∫⁻ z, g z * fairFlip f z ∂ensemble w) =
      ∫⁻ z, fairFlip g z * f z ∂ensemble w := by
  have e : (∫⁻ z, g z * f (flipVelocity z) ∂ensemble w) =
      ∫⁻ z, g (flipVelocity z) * f z ∂ensemble w := by
    simpa only [flip_flip] using (flip_preserves hw).lintegral_comp
      (f := fun z => g (flipVelocity z) * f z) ((hg.comp flip_continuous.measurable).mul hf)
  have left (z) : g z * fairFlip f z =
      (2 : ENNReal)⁻¹ * (g z * f z + g z * f (flipVelocity z)) := by
    rw [fairFlip,mul_left_comm,mul_add]
  have right (z) : fairFlip g z * f z =
      (2 : ENNReal)⁻¹ * (g z * f z + g (flipVelocity z) * f z) := by
    rw [fairFlip,mul_assoc,add_mul]
  simp_rw [left,right]
  erw [lintegral_const_mul _ ((hg.mul hf).add (hg.mul (hf.comp flip_continuous.measurable))),
    lintegral_const_mul _ ((hg.mul hf).add ((hg.comp flip_continuous.measurable).mul hf)),
    lintegral_add_left (hg.mul hf),lintegral_add_left (hg.mul hf),e]
  rfl

/-- Survival means staying in the open cell throughout a leg, including both ends. -/
def survival (φ : ℝ → Phase → Phase) (U : Set Space) (t : ℝ) : Set Phase :=
  {z | ∀ s ∈ Icc 0 t, WithLp.toLp 2 (position (φ s z)) ∈ U}

theorem ReversibleFlow.open_survival (r : ReversibleFlow k B φ) (op : IsOpen U) (t : ℝ) :
    IsOpen (survival φ U t) := by
  let P := fun y : Phase × Icc (0:ℝ) t => WithLp.toLp 2 (position (φ y.2.1 y.1))
  have cp : Continuous position := by
    rw [continuous_pi_iff]
    intro j
    fin_cases j <;> exact continuous_apply _
  have c : Continuous P := (PiLp.continuous_toLp 2 _).comp <|
    cp.comp <| r.joint.comp ((continuous_subtypeVal.comp continuous_snd).prodMk continuous_fst)
  have e : (survival φ U t)ᶜ = Prod.fst '' (P ⁻¹' Uᶜ) := by
    ext z
    simp only [survival,mem_compl_iff,mem_ofPred_eq,mem_image,mem_preimage]
    push Not
    constructor
    · rintro ⟨s,hs,h⟩
      exact ⟨(z,⟨s,hs⟩),h,rfl⟩
    · rintro ⟨⟨z,⟨s,hs⟩⟩,h,rfl⟩
      exact ⟨s,hs,h⟩
  rw [← isClosed_compl_iff,e]
  exact isClosedMap_fst_of_compactSpace _ (op.isClosed_compl.preimage c)

theorem ReversibleFlow.time_add (r : ReversibleFlow k B φ) (hb : ContDiff ℝ 1 B)
    (s t : ℝ) (z : Phase) : φ s (φ t z) = φ (s+t) z := by
  have d (u : ℝ) : HasDerivAt (fun y => φ (y+t) z) (lorentz k B (φ (u+t) z)) u := by
    simpa [Function.comp_def] using (r.ode z (u+t)).scomp u ((hasDerivAt_id' u).add_const t)
  exact congrFun (GlobalODE.unique (GlobalODE.lorentz_c1 k hb)
    (r.ode (φ t z)) d (by simp [r.start])) s

theorem ReversibleFlow.backward_survival (r : ReversibleFlow k B φ) (hb : ContDiff ℝ 1 B)
    (t : ℝ) (z : Phase) :
    φ (-t) z ∈ survival φ U t ↔ ∀ s ∈ Icc 0 t, WithLp.toLp 2 (position (φ (-s) z)) ∈ U := by
  constructor
  · intro m s hs
    have e := m (t-s) ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
    rwa [r.time_add hb,show t-s + -t = -s by ring] at e
  · intro m s hs
    rw [r.time_add hb,show s + -t = -(t-s) by ring]
    exact m (t-s) ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩

def killedLeg (φ : ℝ → Phase → Phase) (U : Set Space) (t : ℝ)
    (f : Phase → ENNReal) (z : Phase) : ENNReal :=
  if z ∈ survival φ U t then f (φ t z) else 0

def backwardLeg (φ : ℝ → Phase → Phase) (U : Set Space) (t : ℝ)
    (f : Phase → ENNReal) (z : Phase) : ENNReal :=
  if φ (-t) z ∈ survival φ U t then f (φ (-t) z) else 0

def killedBackward (φ : ℝ → Phase → Phase) (U : Set Space) (t : ℝ)
    (f : Phase → ENNReal) := backwardLeg φ U t (fairFlip f)

def forward (φ : ℝ → Phase → Phase) (U : Set Space) (t : ℝ)
    (g : Phase → ENNReal) := fairFlip (killedLeg φ U t g)

namespace ReversibleFlow

variable (r : ReversibleFlow k B φ)
include r

theorem measurable_killedLeg (op : IsOpen U) (t : ℝ) (hf : Measurable f) :
    Measurable (killedLeg φ U t f) := by
  have m : Measurable (φ t) := (r.joint.comp (continuous_const.prodMk continuous_id)).measurable
  exact (hf.comp m).indicator (r.open_survival op t).measurableSet

theorem measurable_backwardLeg (op : IsOpen U) (t : ℝ) (hf : Measurable f) :
    Measurable (backwardLeg φ U t f) := by
  have m : Measurable (φ (-t)) := (r.joint.comp (continuous_const.prodMk continuous_id)).measurable
  exact (hf.indicator (r.open_survival op t).measurableSet).comp m

theorem measurable_killedBackward (op : IsOpen U) (t : ℝ) (hf : Measurable f) :
    Measurable (killedBackward φ U t f) :=
  r.measurable_backwardLeg op t (measurable_fairFlip hf)

theorem measurable_forward (op : IsOpen U) (t : ℝ) (hg : Measurable g) :
    Measurable (forward φ U t g) :=
  measurable_fairFlip (r.measurable_killedLeg op t hg)

theorem dual_leg (hw : Measurable w) (op : IsOpen U) (t : ℝ)
    (hg : Measurable g) (hf : Measurable f) :
    (∫⁻ z, g z * backwardLeg φ U t f z ∂ensemble w) =
      ∫⁻ z, killedLeg φ U t g z * f z ∂ensemble w := by
  have m : Measurable (fun z => g z * backwardLeg φ U t f z) :=
    hg.mul (r.measurable_backwardLeg op t hf)
  rw [← (r.preserves t hw).lintegral_comp m]
  apply lintegral_congr
  intro z
  simp only [backwardLeg,killedLeg,r.inverse]
  split <;> simp

theorem dual_killed (hw : Measurable w) (op : IsOpen U) (t : ℝ)
    (hg : Measurable g) (hf : Measurable f) :
    (∫⁻ z, g z * killedBackward φ U t f z ∂ensemble w) =
      ∫⁻ z, forward φ U t g z * f z ∂ensemble w :=
  (r.dual_leg hw op t hg (measurable_fairFlip hf)).trans
    (dual_flip hw (r.measurable_killedLeg op t hg) hf)

end ReversibleFlow
end PlasmaLean.Circular.Liouville
