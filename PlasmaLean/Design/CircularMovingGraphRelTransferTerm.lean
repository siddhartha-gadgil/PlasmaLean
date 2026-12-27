/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTransferPoint
public import PlasmaLean.Design.CircularMovingGraphRelMildTerm

/-! # Compact, matched losses and reset gains on a momentum fiber -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
open Fields Set MeasureTheory Filter Topology Metric Mild Flight.Species RelFiber
open Kernel.Local.Reaction (place place_meas place_integral)
open scoped ENNReal NNReal


namespace Rate
variable {a : Block} (r : Rate a 1)

theorem charged (q : Fin 6 → ℝ) (same : q a.src = q a.dst) (t : ℝ) (u : Cell) :
    (∫ y, r.gain t u y * q y.1 ∂μ) = r.max * ∫ y, u y * q y.1 ∂μ := by
  have be (y : Flight.Species.Momentum) : a.birth y * q y.1 = a.birth y * q a.src := by
    by_cases e : y.1 = a.dst
    · rw [e,same]
    simp [Block.birth,place,e]
  have te (y : Flight.Species.Momentum) : a.take u y * q y.1 = a.take u y * q a.src := by
    by_cases e : y.1 = a.src
    · rw [e]
    simp [Block.take,Block.mask,place,e]
  have b := memLp_one_iff_integrable.mp (a.birth_mem 1)
  have k : (∫ y, a.birth y ∂μ) = 1 := (place_integral _ _).trans a.unit
  calc
    _ = ∫ y, r.max * (u y * q y.1) +
        r.val t u * ((a.count u * a.birth y - a.take u y) * q a.src) ∂μ := by
      apply integral_congr_ae
      filter_upwards [r.gain_ae t u] with y e
      rw [e,add_mul,mul_assoc,mul_assoc,sub_mul,mul_assoc,be,te]
      ring
    _ = _ := by
      rw [integral_add ((Mild.weighted q u).const_mul _)
        ((((b.const_mul _).sub' (a.take_int u)).mul_const _).const_mul _),
        integral_const_mul,integral_const_mul,integral_mul_const,
        integral_sub (b.const_mul _) (a.take_int u),integral_const_mul,k]
      unfold Block.count
      ring

def term (q : Fin 6 → ℝ) (same : q a.src = q a.dst) (src : a.src ∉ fuels) (dst : a.dst ∉ fuels) :
    SourceTerm q r.max (r.J*a.H) a.W r.gain := by
  let g := r.regular (Or.inl rfl)
  exact ⟨g.choose,g.choose_spec.1,g.choose_spec.2.1,g.choose_spec.2.2,
    r.max.coe_nonneg,mul_nonneg r.jp a.hp,fun t _ _ h => r.box t h,
    fun t u => (r.fuel src dst t u).mono fun _ e k => (e k).le,
    r.charged q same, fun t _ h => r.reaches t h⟩
