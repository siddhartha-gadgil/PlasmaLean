/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGateNumber
public import PlasmaLean.Design.CircularMovingGraphRelControl

/-! # Window-independent radiation bounds on the momentum fiber -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
open Set Mild
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

open Kernel.Local.Reaction (Activation)

open Real

/-- Smoothly saturate the nonnegative count above its working range. -/
def saturate (M x : ℝ) :=
  x * (1 - smoothTransition (x-M)) + (M+1)*smoothTransition (x-M)

theorem Reg.saturate_count {f : ℝ → Cell → ℝ} (a : Reg f) (M : ℝ) :
    Reg (fun t u => saturate M (f t u)) := by
  have b := (a.sub (Reg.constant M)).switch
  exact (a.mul ((Reg.constant 1).sub b)).add ((Reg.constant (M+1)).mul b)

theorem saturate_eq {M x : ℝ} (h : x ≤ M) : saturate M x = x := by
  simp [saturate,smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)]

theorem saturate_bounds {M x : ℝ} (p : 0 ≤ M) (q : 0 ≤ x) :
    saturate M x ∈ Icc 0 (M+1) := by
  have h := smoothTransition.nonneg (x-M)
  have g := sub_nonneg.mpr (smoothTransition.le_one (x-M))
  unfold saturate
  refine ⟨by positivity,?_⟩
  by_cases l : x ≤ M+1
  · nlinarith [mul_le_mul_of_nonneg_right l g]
  simp [smoothTransition.one_of_one_le (show 1 ≤ x-M by linarith)]

namespace Window
variable (w : Window) (b : Calibrated)

theorem mean_range (u : Cell) : w.mean b 0.6 u ∈ Icc 1 55 := by
  have up := b.electrons.2.1.upper
  have bd : 55^2/(2*restEnergy Bosch.electron) ≤ 4 := by
    apply (div_le_iff₀ (by linarith [mass_bounds.1])).mpr
    linarith [mass_bounds.1]
  obtain ⟨h,k⟩ := w.bounds b (e₀:=0.6) u
  constructor <;> linarith [b.electrons.1.below]

theorem temperature_root : Reg (fun _ u => Real.sqrt (2*w.mean b 0.6 u/3)) := by
  have a := w.mean_reg b (by norm_num : (0:ℝ) < 0.6)
  refine a.smoothOn (h:=fun x => Real.sqrt (2*x/3)) (fun _ u => w.mean_range b u) ?_
  apply ContDiffOn.sqrt (by fun_prop)
  intro x hx
  linarith [hx.1]

/-- Sum of ion counts weighted by squared charge. Both helium species contribute. -/
def ions (u : Cell) :=
  w.number 0 u + w.number 1 u + 4*(w.number 3 u + w.number 4 u)

include b in
theorem ions_reg : Reg (fun _ => w.ions) :=
  ((w.number_reg b 0).add (w.number_reg b 1)).add ((Reg.constant 4).mul
    ((w.number_reg b 3).add (w.number_reg b 4)))

include b in
theorem ions_nonneg (u : Cell) : 0 ≤ w.ions u := by
  unfold ions
  linarith [w.number_nonneg b 0 u,w.number_nonneg b 1 u,w.number_nonneg b 3 u,
    w.number_nonneg b 4 u]

/-- Volumetric free-free loss in units of keV per core reference electron per second.
Saturation never changes the law when the charged number is at most four. -/
def lossRad (u : Cell) :=
  (5.35/160.2176634)*10*saturate 4 (w.number 2 u)*saturate 16 (w.ions u)*
    Real.sqrt (2*w.mean b 0.6 u/3)

theorem lossRad_reg : Reg (fun _ => w.lossRad b) :=
  (((Reg.constant ((5.35/160.2176634)*10)).mul
    ((w.number_reg b 2).saturate_count 4)).mul
    ((w.ions_reg b).saturate_count 16)).mul (w.temperature_root b)

theorem lossRad_range (u : Cell) : w.lossRad b u ∈ Icc 0 200 := by
  obtain ⟨e,k⟩ := saturate_bounds (by norm_num : (0:ℝ) ≤ 4) (w.number_nonneg b 2 u)
  obtain ⟨i,h⟩ := saturate_bounds (by norm_num : (0:ℝ) ≤ 16) (w.ions_nonneg b u)
  have r : Real.sqrt (2*w.mean b 0.6 u/3) ≤ 7 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> linarith [(w.mean_range b u).2]
  unfold lossRad
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ ((5.35:ℝ)/160.2176634)*10*(4+1)*(16+1)*7 := by gcongr
    _ ≤ 200 := by norm_num

theorem has_radiation :
    ∃ a : Power, a.val = (fun _ => w.lossRad b) ∧ a.max = 200 :=
  (w.lossRad_reg b).power (M:=200) (by norm_num) (fun _ => w.lossRad_range b)

/-- The regular clipped power. Its upper bound is independent of the clipping windows. -/
def radiation : Power := (w.has_radiation b).choose

theorem radiation_max : (w.radiation b).max = 200 := (w.has_radiation b).choose_spec.2

theorem radiation_eq (t : ℝ) (u : Cell) (h : w.charged u ≤ 4) :
    (w.radiation b).val t u = (5.35/160.2176634)*10*w.number 2 u*w.ions u*
      Real.sqrt (2*w.mean b 0.6 u/3) := by
  have e := w.number_nonneg b 2 u
  have d := w.number_nonneg b 0 u
  have a := w.number_nonneg b 1 u
  unfold charged at h
  have p : w.number 2 u ≤ 4 := by
    linarith [w.number_nonneg b 3 u,w.number_nonneg b 4 u]
  have q : w.ions u ≤ 16 := by unfold ions; linarith
  simp only [radiation,(w.has_radiation b).choose_spec.1,lossRad,saturate_eq p,saturate_eq q]

/-- With a common gate that vanishes above the charged-count cap, the activated
formula is exact on every fiber, including vacuum and the transition region. -/
theorem radiation_activated (θ : Activation 1)
    (off : ∀ t u, 4 < w.charged u → θ.value t u = 0) (t : ℝ) (u : Cell) :
    θ.value t u * (w.radiation b).val t u =
      θ.value t u * ((5.35/160.2176634)*10*w.number 2 u*w.ions u*
        Real.sqrt (2*w.mean b 0.6 u/3)) := by
  rcases le_or_gt (w.charged u) 4 with h | h
  · rw [w.radiation_eq b t u h]
  simp only [off t u h,zero_mul]

/-- The homogeneous controller quotes loss per electron, hence the extra density factor. -/
theorem radiation_control (c : Control) (t : ℝ) (u : Cell) (h : w.charged u ≤ 4)
    (e : w.number 2 u = c.N) (i : w.ions u = c.N*(1+2*c.s.burn t))
    (m : w.mean c.p 0.6 u = c.k t) :
    (w.radiation c.p).val t u = c.N*c.B t := by
  rw [w.radiation_eq c.p t u h,e,i,m,Control.B]
  ring

end Window

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
