/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnSide

/-! # The transverse term of the kinetic null identity vanishes exactly -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

open Average

theorem plane_split (v : Space) :
    v - v 2 • axis = v 0 • coord 0 + v 1 • coord 1 := by
  ext i
  fin_cases i <;> simp [axis,coord]

theorem Parallel.side {m q : Fin 6 → ℝ} (pm : ∀ i, 0 < m i)
    {σ t s T b : ℝ} {j : Fin 3} {χ : Space → ℝ} {f : ℝ → Total}
    (h : Parallel (f s) b) (sf : Supported T f) (hs : s ∈ Icc 0 T)
    (l : Mode σ j) (c : ContDiff ℝ 1 χ) (k : HasCompactSupport χ)
    (off : ∀ x, χ (x - (σ*(s-t)) • axis) ≠ 0 → ‖x‖ ≤ b) :
    Pulse.moment (sideW m q σ j t χ) s (f s) = 0 := by
  let M := fun l : Fin 3 => fun y : Species.Momentum =>
    V (m y.1) y.2 l * weight m q σ j y.1 y.2
  let g := fun l : Fin 3 => fun z : Phase => f s z * M l z.2
  have i (d : Fin 3) : Integrable (g d) ν := by
    obtain ⟨C,cp,o⟩ := sf
    apply Pulse.moment_int (φ := fun i z => V (m i) z.2.2 d * weight m q σ j i z.2.2)
      _ cp (o s hs)
    intro i
    have a := (V_smooth (pm i)).continuous
    have b := (weight_smooth (q:=q) pm l i).continuous
    fun_prop
  have e₀ := h.cancel (M 0) (i 0) c k off
    (v := coord 0) (by simp [axis,coord,PiLp.inner_apply])
  have e₁ := h.cancel (M 1) (i 1) c k off
    (v := coord 1) (by simp [axis,coord,PiLp.inner_apply])
  have u (d : Fin 3) := (side_deriv (i d) c k ((σ*(s-t)) • axis) (coord d)).1
  unfold Pulse.moment
  refine Eq.trans ?_ ((integral_add (u 0) (u 1)).trans ((congrArg₂ (·+·) e₀ e₁).trans (add_zero _)))
  apply integral_congr_ae
  filter_upwards with z
  simp only [Pulse.eval,sideW,plane_split,map_add,map_smul,smul_eq_mul,g,M]
  ring

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
