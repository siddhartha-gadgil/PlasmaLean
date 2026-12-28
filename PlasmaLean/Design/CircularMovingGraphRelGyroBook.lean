/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGyroWindow
public import PlasmaLean.Design.CircularMovingGraphRelZone

/-! # Identical energy books and a necessary heat input for unchanged stocks -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open GraphMetric GraphMetric.Cuts Mild.Pulse.Spatial

namespace Gyro


open Kernel

variable {a : Preparation} {c N B t : ℝ} (z : Zone a c N)

/-- Let L denote the additional net energy lost by the electrons to
the photon field. A feasible split leaves all charged and neutron
stocks unchanged and retains a nonnegative controllable heat sink. -/
def Split (L : ℝ → ℝ) : Prop :=
  Book z.s z.fuel z.control.k z.neutron z.loss
    (fun t => z.control.B t + L t) (fun t => z.control.C t - L t) ∧
  ∀ t ∈ Icc (0:ℝ) 10, 0 ≤ z.control.C t - L t

theorem rebook {L : ℝ → ℝ} (q : ContinuousOn L (Icc 0 10))
    (b : ∀ t ∈ Icc (0:ℝ) 10, L t ≤ z.control.C t) : Split z L := by
  refine ⟨?_,fun t h => sub_nonneg.mpr (b t h)⟩
  refine ledger z.s z.d (fun _ _ => rfl) (fun _ _ => rfl) measurable_subtypeVal
    isotropic_unit isotropic_center ?_ (z.control.continuous_B.add q) (z.control.continuous_C.sub q)
  intro t h
  convert (z.control.electron_balance h).hasDerivWithinAt (s:=Icc (0:ℝ) 10) using 1
  change 3*z.s.energy t - 22.5*(3*z.s.fast t) - (z.control.B t+L t) -
    (z.control.C t-L t) = 3*z.s.energy t - 22.5*(3*z.s.fast t) - z.control.B t - z.control.C t
  ring

/-- The differential law an alternative with instantaneous photon
loss L, exhaust X and added heating H would have to satisfy. -/
def Balance (L X H : ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivWithinAt z.thermal
    (3*z.s.energy t - z.loss t - z.control.B t - L t - X t + H t) (Icc 0 10) t

theorem required {L X H : ℝ → ℝ} (h : t ∈ Ioo 0 10) (v : Balance z L X H t) :
    H t = L t + X t - z.control.C t := by
  have n := Icc_mem_nhds h.1 h.2
  have e : HasDerivAt z.thermal
      (3*z.s.energy t-z.loss t-z.control.B t-z.control.C t) t :=
    (z.book.thermal t (Ioo_subset_Icc_self h)).hasDerivAt n
  linarith only [e.unique (HasDerivWithinAt.hasDerivAt v n)]

theorem low {f : ℝ → ℝ} (k : ContinuousOn f (Icc 0 10))
    (p : ∀ t ∈ Icc (0:ℝ) 10, 0 ≤ f t ∧ f t*B^2 ≤ 1) :
    Split z (loss z.control B f) ∧ ∀ t ∈ Icc (0:ℝ) 10,
      0 ≤ loss z.control B f t ∧ 0.16 < z.control.C t - loss z.control B f t := by
  have v := fun t h => margin z.control (f:=f) h (p t h).1 (p t h).2
  refine ⟨rebook z ((continuous_gross z.control).mul (k.mul continuousOn_const)) ?_,v⟩
  intro t h
  linarith only [(v t h).2]

/-- This exhibits a strictly positive escape law at any fixed field.
Its physical realization would require a separate absorption model. -/
theorem algebraic (B : ℝ) :
    let f := fun _ : ℝ => 1/(1+B^2)
    (∀ t, f t ∈ Ioc (0:ℝ) 1) ∧ Split z (loss z.control B f) := by
  dsimp only
  have w : 0 < 1+B^2 := by positivity
  refine ⟨fun _ => ⟨by positivity,(div_le_iff₀ w).mpr (by nlinarith)⟩,
    (low z continuousOn_const ?_).1⟩
  intro _ _
  rw [div_mul_eq_mul_div]
  exact ⟨by positivity,(div_le_iff₀ w).mpr (by linarith)⟩

end Gyro
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
