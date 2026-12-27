/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnThermalBudget
public import PlasmaLean.Design.CircularMovingGraphRelColumnInventoryRate

/-! # Thermal slots of the physical law -/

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
open Rel.Kernel Rel.Kernel.Local

open Rel.Transfer Kernel.Local.Reaction
variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

namespace Inventory
variable {z} (p : Inventory z) {P : Parameters} {g : Space → ℝ}

theorem slow_test (ht : t ∈ Icc 0 10) (P : Parameters) (cg : Continuous g) :
    Integrable (fun x => rawLaw a.p P (p.cell t) (3,x) * g x) ∧
    (∫ x, rawLaw a.p P (p.cell t) (3,x) * g x) = N * z.slowSource g t := by
  have m : Measurements z (p.cell t) t := p.test ht
  have eq (x : Space) : rawLaw a.p P (p.cell t) (3,x) * g x =
      (3 * (N * z.s.fast t)) * (a.p.ash.density x * g x) := by
    rw [rawLaw,m.gate ht,m.fast ht]
    norm_num [Reaction.physical,Reaction.place]
    ring
  have j : (z.helium t).real univ = z.s.fast t := by
    have l := (z.emissions ht).1
    change (z.helium t).real univ + (z.s.burn t - z.s.fast t) = _ at l
    linarith
  simp_rw [eq]
  refine ⟨(a.p.ash.window.product cg).const_mul _,?_⟩
  have v : (∫ x, a.p.ash.density x * g x) = ∫ x, g x ∂a.p.ash.law :=
    (Species.Packet.electron a.p.ash).eval g cg.measurable
  rw [Zone.slowSource,j,integral_const_mul,v]
  ring

variable (ht : t ∈ Icc 0 10) (hc : P.c = c) (hq : P.q = 0.01)
include ht hc hq

theorem electron_point (x : Space) :
    rawLaw a.p P (p.cell t) (2,x) = z.control.source t (p.cell t (2,x))
      (N*a.p.low.density x) (N*a.p.high.density x) := by
  have m : Measurements z (p.cell t) t := p.test ht
  have n : N ≠ 0 := by linarith [z.density.1]
  rw [rawLaw,m.gate ht,m.removed (p.rawScore ht hc hq _) (p.rawScore ht hc hq _) ht,
    m.deposit ht,m.electron ht,m.mean ht,mul_div_mul_left _ _ n,mul_div_mul_left _ _ n]
  norm_num [Reaction.physical,Reaction.place,Control.source,Control.hot,Control.cold]
  exact add_comm _ _


theorem electron_test (cg : Continuous g) :
    Integrable (fun x => rawLaw a.p P (p.cell t) (2,x) * g x) ∧
    (∫ x, rawLaw a.p P (p.cell t) (2,x) * g x) = N * z.electronSource g t := by
  have j : Integrable (fun x => p.cell t (2,x) * g x) := by
    apply ((((p 2).smooth_at t).continuous.mul cg).integrable_of_hasCompactSupport
      ((p 2).compact_at t).mul_right |>.const_mul N).congr
    filter_upwards [p.slot t 2] with x hx
    rw [hx,mul_assoc,Pi.mul_apply]
  have m := (a.p.low.window.product cg).const_mul N
  have n := (a.p.high.window.product cg).const_mul N
  have l : (∫ x, a.p.low.density x * g x) = ∫ x, g x ∂a.p.low.law :=
    (Species.Packet.electron a.p.low).eval g cg.measurable
  have h : (∫ x, a.p.high.density x * g x) = ∫ x, g x ∂a.p.high.law :=
    (Species.Packet.electron a.p.high).eval g cg.measurable
  have e : (∫ x, p.cell t (2,x) * g x) = N * ∫ x, g x ∂z.electronFlow t :=
    p.test ht 2 g cg.measurable
  simp_rw [p.electron_point ht hc hq,Control.source,add_mul,mul_assoc,sub_mul,mul_assoc]
  refine ⟨((n.sub j).const_mul _).add ((m.sub j).const_mul _),?_⟩
  rw [integral_add,
    integral_const_mul,integral_const_mul,integral_sub n j,integral_sub m j,
    integral_const_mul,integral_const_mul,e,l,h,Zone.electronSource,Control.source]
  · ring
  · exact (n.sub j).const_mul _
  · exact (m.sub j).const_mul _

end Inventory
end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
