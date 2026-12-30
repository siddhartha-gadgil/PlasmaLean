/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSurvivorStock

/-! # Strict comparison with the frozen initial reactivity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract Fields Real
open scoped NNReal RealInnerProductSpace
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

namespace Kernel.Zone

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

open Selection

/-- The event rate in each homogeneous zone is strictly smaller at all positive times
than in the frozen model initialized with the same cross-section average. -/
theorem strict_rate (h : t ∈ Ioc 0 10) :
    let y := mean (law a.ht) (law a.ht) (kernel c a.θ) z.u z.v 0
    z.control.r.rate t < 0.01*N*y/(4*(1+0.01*N*t/2*y)^2) := by
  have i := Ioc_subset_Icc_self h
  exact selected_envelope z.d i _
    (z.selected_strict (left_mem_Icc.mpr z.d.duration.1) i h.1)
    ((mean_initial z.d).trans_le (cut z.fit a.ht).1.2.le)

theorem rate_window (h : t ∈ Icc 0 10) :
    z.control.r.rate t ∈ Ioo (0.0063725*N*Real.exp (-0.043*t))
      (0.01*N*2.607/(4*(1+0.01*N*t/2*2.607)^2)) :=
  ⟨(z.rate_scaled h).1,envelope z.d h _ (cut z.fit a.ht).1.2 le_rfl⟩

/-- The reciprocal unburnt fraction advances at the rate set by the surviving mean. -/
theorem strict_inverse (h : t ∈ Ioc 0 10) :
    let y := mean (law a.ht) (law a.ht) (kernel c a.θ) z.u z.v
    (mass (law a.ht) z.u t)⁻¹ ∈ Ioo (1+0.01*N*t/2*y t) (1+0.01*N*t/2*y 0) := by
  have p := z.density_positive
  have ct : ContinuousOn (fun s => (mass (law a.ht) z.u s)⁻¹) (Icc 0 t) :=
    ((mass_continuous z.d).inv₀ (fun _ j => (mass_pos z.d j).ne')).mono (Icc_subset_Icc_right h.2)
  obtain ⟨s,j,w⟩ := exists_hasDerivAt_eq_slope _
    (fun s => 0.01*N/2 * mean (law a.ht) (law a.ht) (kernel c a.θ) z.u z.v s)
    h.1 ct (fun _ i => inverse_deriv z.d ⟨i.1,i.2.trans_le h.2⟩)
  have e := (eq_div_iff (sub_pos.mpr h.1).ne').mp w
  rw [mass_zero z.d,inv_one] at e
  have i : s ∈ Icc 0 10 := ⟨j.1.le,j.2.le.trans h.2⟩
  have l := z.selected_strict i (Ioc_subset_Icc_self h) j.2
  have r := z.selected_strict (left_mem_Icc.mpr z.d.duration.1) i j.1
  constructor
  · linarith only [e,mul_lt_mul_of_pos_left l (mul_pos p h.1)]
  · linarith only [e,mul_lt_mul_of_pos_left r (mul_pos p h.1)]

end Kernel.Zone

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
