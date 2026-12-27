/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRadialLaunch
public import PlasmaLean.Design.CircularMovingGraphRelProduct

/-! # Full momentum-space pressure in a homogeneous reacting region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

/-- Weighting a momentum law by its particle abundance scales every pressure
entry and preserves zero current and absolute integrability. -/
theorem MomentumLaw.weight {ρ : Measure Space} {m U s : ℝ} (h : MomentumLaw ρ m U)
    (p : 0 ≤ s) : MomentumLaw (ENNReal.ofReal s • ρ) m (U*s) := by
  have := h.finite
  refine ⟨⟨?_⟩,fun e => (h.spherical e).smul_measure _,?_,
    h.integrable.smul_measure ENNReal.ofReal_ne_top,?_,
    fun a b => (h.stress_int a b).smul_measure ENNReal.ofReal_ne_top,?_⟩
  · rw [smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  · unfold pressureMoment
    rw [integral_smul_measure,ENNReal.toReal_ofReal p,smul_eq_mul]
    change s*pressureMoment ρ m = _
    rw [h.moment,mul_comm]
  · rw [integral_smul_measure,h.current,smul_zero]
  · intro a b
    rw [stress,integral_smul_measure,ENNReal.toReal_ofReal p,smul_eq_mul]
    change s*stress ρ m a b = _
    rw [h.tensor]
    ring

namespace Zone

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

/-- The physical deuteron momentum measure, per initial electron. -/
def deuterons (t : ℝ) := survivorLaw a.ht Bosch.D z.u t

/-- The physical triton momentum measure, per initial electron. -/
def tritons (t : ℝ) := survivorLaw a.ht Bosch.Tm z.v t

/-- The law of the thermalized helium includes its actual abundance. -/
def slow (t : ℝ) := ENNReal.ofReal (z.control.ash t) • a.p.ash.law

/-- The electron mixture law. There is one electron per initial electron. -/
def electrons (h : t ∈ Icc (0:ℝ) 10) := (z.control.profile h).law

/-- The fast alpha inventory has a physical scalar pressure law with zero
current, obtained from the isotropic birth kernel and the transfer equation. -/
theorem fast_law (h : t ∈ Icc (0:ℝ) 10) :
    MomentumLaw (z.helium t) Collision.A (z.s.weight t) := by
  have fin : IsFiniteMeasure (z.helium t) := (populations z.d).1.2.1 t
  have s : Spherical (z.helium t) := fun e => (product_radial a.ht z.d e t).1
  have b : ∀ᵐ p ∂z.helium t, shellK Collision.A p ≤ 6100 :=
    (product_support a.ht z.d t).1.mono fun _ hx => hx.2.le
  exact momentum_law s Collision.positive.2.2.1 b
    (alpha_moments z.fit a.ht z.d z.s h).2

/-- Physical pressure and current of the slow ash and the controlled electrons. -/
theorem profile_laws (h : t ∈ Icc (0:ℝ) 10) :
    MomentumLaw (z.slow t) Collision.A (a.p.ash.pressure*z.control.ash t) ∧
    MomentumLaw (z.electrons h) (restEnergy Bosch.electron) (z.control.profile h).pressure :=
  ⟨(profile_law a.p.ash (by linarith only [mass_bounds.2.2.2.2])).weight
      (sub_nonneg.mpr (z.s.counts h).2.1),
    profile_law (z.control.profile h) (by linarith only [mass_bounds.1])⟩

/-- Individual charged populations measured in physical momentum space.
Fast and slow helium contribute one retained nucleus per reaction. -/
theorem particle_counts (h : t ∈ Icc (0:ℝ) 10) :
    (z.deuterons t).real univ = 1/2-z.s.burn t ∧
    (z.tritons t).real univ = 1/2-z.s.burn t ∧
    (z.slow t).real univ + (z.helium t).real univ = z.s.burn t ∧
    (z.electrons h).real univ = 1 := by
  have f := (survivor_readout a.ht (by norm_num [Bosch.D] : 0 < Bosch.D)
    Collision.masses.1 (z.d.du t h).1 (z.d.fraction h)).1
  have g := (survivor_readout a.ht (by norm_num [Bosch.Tm] : 0 < Bosch.Tm)
    Collision.masses.2.1 (z.d.dv t h).1 (z.d.flip.fraction h)).1
  refine ⟨f.trans (z.fuels h).1,g.trans (z.fuels h).2,?_,?_⟩
  · have p : 0 ≤ z.control.ash t := sub_nonneg.mpr (z.s.counts h).2.1
    rw [slow,measureReal_def,smul_apply,smul_eq_mul,measure_univ,mul_one,
      ENNReal.toReal_ofReal p,add_comm]
    exact (z.emissions h).1
  · unfold electrons
    exact probReal_univ

end Zone

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
