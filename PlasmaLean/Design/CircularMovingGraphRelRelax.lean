/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelControl
public import PlasmaLean.Design.CircularMovingGraphRelProfile

/-! # The two radial electron profiles solve the relaxation equation pointwise -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
open MeasureTheory Set PlasmaLean.Circular.Construction.Flow.Persist.Burn


namespace Control
open Fields

variable (c : Control) {t : ℝ}

def hot (t : ℝ) := c.heat t / (c.p.high.energy-c.k t)
def cold (t : ℝ) := (c.B t+c.C t) / (c.k t-c.p.low.energy)
def source (t y a b : ℝ) := c.hot t*(b-y) + c.cold t*(a-y)
def g (t : ℝ) (x : Space) :=
  c.N*mix (c.u t) (c.p.low.density x) (c.p.high.density x)

theorem positive (h : t ∈ Icc 0 10) : 0 ≤ c.hot t ∧ 0 < c.cold t := by
  obtain ⟨k,l⟩ := c.plateau h
  exact ⟨div_nonneg (c.heating h) (by linarith only [l]),
    div_pos (by linarith only [(c.radiation h).1,c.cooling h]) (by linarith only [k])⟩

theorem number (t : ℝ) : c.source t c.N c.N c.N = 0 := by
  simp [source]

theorem energy (h : t ∈ Icc 0 10) :
    c.source t (c.k t) c.p.low.energy c.p.high.energy = c.heat t-c.B t-c.C t := by
  obtain ⟨k,l⟩ := c.plateau h
  rw [source,hot,cold,div_mul_cancel₀ _ (by linarith only [l]),
    ← neg_sub (c.k t) c.p.low.energy,mul_neg,div_mul_cancel₀ _ (by linarith only [k])]
  ring

/-- Apply the two-channel equation to any pair of profile observables. -/
theorem mix_rate (h : t ∈ Icc 0 10) (a b : ℝ) :
    HasDerivAt (fun z => c.N*mix (c.u z) a b)
      (c.source t (c.N*mix (c.u t) a b) (c.N*a) (c.N*b)) t := by
  have q := (c.switch h).2
  unfold power at q
  have e : c.source t (c.k t) c.p.low.energy c.p.high.energy = c.slope*c.G t := by
    rw [c.energy h]
    linarith only [q]
  have l := c.p.slope.1
  have a₁ : c.p.high.energy-c.p.low.energy ≠ 0 := by linarith only [l]
  have f : (fun z => c.N*mix (c.u z) a b) =
      fun z => c.N*(a+(b-a)/18*(c.u z-13)) := by
    funext z
    unfold mix
    ring
  rw [f]
  convert ((((c.du h).sub_const 13).const_mul ((b-a)/18)).const_add a).const_mul c.N using 1
  apply mul_right_cancel₀ a₁
  calc
    _ = c.N*(b-a)*c.source t (c.k t) c.p.low.energy c.p.high.energy := by
      unfold source k mix
      ring
    _ = _ := by rw [e,slope]; ring

/-- Pointwise evolution in the full electron momentum variable. -/
theorem equation (h : t ∈ Icc 0 10) (x : Space) :
    HasDerivAt (fun u => c.g u x)
      (c.hot t*(c.N*c.p.high.density x-c.g t x) +
       c.cold t*(c.N*c.p.low.density x-c.g t x)) t :=
  c.mix_rate h _ _

theorem u_range (h : t ∈ Icc 0 10) : 16.74 < c.u t ∧ c.u t ≤ 30.035-c.s.weight t :=
  (c.readout h).range

theorem inside (h : t ∈ Icc 0 10) : c.u t ∈ Icc 13 31 := by
  constructor <;> linarith only [(c.u_range h).1,(c.u_range h).2,(c.s.transferred h).1]

def profile (h : t ∈ Icc 0 10) := c.p.blend (c.inside h)

theorem values (h : t ∈ Icc 0 10) :
    (c.profile h).pressure = c.u t ∧ (c.profile h).energy = c.k t ∧
    (c.profile h).velocity = mix (c.u t) c.p.low.velocity c.p.high.velocity :=
  c.p.blend_values (c.inside h)

theorem integrals (h : t ∈ Icc 0 10) :
    let m := restEnergy Bosch.electron
    (∀ x, 0 ≤ c.g t x) ∧ (∫ x, c.g t x) = c.N ∧
    (∫ x, c.g t x*shellK m x) = c.N*c.k t ∧
    (∫ x, c.g t x*(inner ℝ x (Profile.speedVector m x)/2)) = c.N*c.u t ∧
    (∫ x, c.g t x • Profile.speedVector m x) = 0 ∧
    (∫ x, c.g t x*(m*‖Profile.speedVector m x‖^2/2)) = c.N*(c.profile h).velocity := by
  let p := c.profile h
  have e (x) : c.g t x = c.N*p.density x := rfl
  have m : 0 < restEnergy Bosch.electron := by linarith only [mass_bounds.1]
  dsimp only
  simp_rw [e,mul_assoc,mul_smul,integral_const_mul,integral_smul,p.unit,mul_one]
  refine ⟨fun x => mul_nonneg (by linarith only [c.density.1]) (p.window.nonneg x),
    trivial,?_,?_,?_,?_⟩
  · exact congrArg (c.N*·) (c.values h).2.1
  · rw [← p.physical]
    exact congrArg (c.N*·) (c.values h).1
  · rw [(p.zero_velocity m).2,smul_zero]
  · rw [← p.physical_velocity]

end Control

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
