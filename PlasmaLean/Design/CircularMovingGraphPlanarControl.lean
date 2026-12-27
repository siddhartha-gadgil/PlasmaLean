/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarReaction

/-! # Charge and kinetic source bounds for the full physical collision law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric
open Bath.Burn.Rel Bath.Burn.Rel.Flight Bath.Burn.Rel.Flight.Species
open Bath.Burn.Rel.Kernel.Local.Reaction
open Bath.Burn.Rel.Mild
open Average (V)
open scoped ENNReal
open Transfer
namespace Kinetic

private theorem change_const (w : Window) {m cap : ℝ} (a : Profile m cap) (i j : Fin 6)
    {u : Cell} (h : Box w.M u) (f : Species.Momentum → ℝ) (c : ℝ)
    (p : ∀ x, f (i,x) = c) (q : ∀ x, f (j,x) = c) :
    w.changeMoment a i j u f = 0 := by
  simp only [Window.changeMoment,p,q,integral_mul_const,a.unit,one_mul,Window.number,h.fix,
    sub_self]

variable {P : Parameters} {R : ℝ} {s : Sensors} {u : Cell}
    (b : Calibrated) (a : StoppedCell P s R u)

include a

private theorem transfer_const (f : Species.Momentum → ℝ) (c : ∀ i, Continuous (fun x => f (i,x)))
    (A E : ℝ) (p : ∀ x, f (4,x) = A) (q : ∀ x, f (3,x) = A) (d : ∀ x, f (2,x) = E) :
    integralTest f (s.gain b P 0 u - Sensors.shift P • u) = 0 := by
  rw [(a.transfer b 0 c).2, change_const s.w b.ash 4 3 a.fast f A p q,
    change_const s.v b.low 2 2 a.box f E d d, change_const s.v b.high 2 2 a.box f E d d]
  ring

/-- Alpha slowing conserves charged particle number. Electron replacement
preserves the number of electrons. The net power is nonpositive. -/
private theorem transfer_inventory :
    integralTest weight (s.gain b P 0 u - Sensors.shift P • u) ≤ 0 := by
  have c (i : Fin 6) : Continuous (fun x => Window.kineticTest (i,x)) :=
    (shellK_smooth (masses_pos i)).continuous
  have d (i : Fin 6) : Continuous (fun x => weight (i,x) - Window.kineticTest (i,x)) :=
    (weight_cont i).sub (c i)
  have h := transfer_const b a (fun y => weight y - Window.kineticTest y) d 1 1
    (fun x => by change 1 + cost (4,x) - cost (4,x) = 1; ring)
    (fun x => by change 1 + cost (3,x) - cost (3,x) = 1; ring)
    (fun x => by change 1 + cost (2,x) - cost (2,x) = 1; ring)
  unfold integralTest at h ⊢
  simp_rw [mul_sub] at h
  rw [integral_sub (a.transfer b 0 weight_cont).1
    (a.transfer b 0 (φ:=Window.kineticTest) c).1,s.control_kinetic b P 0 a.box] at h
  rw [sub_eq_zero.mp h]
  exact neg_nonpos.mpr (mul_nonneg ((s.theta b).bound 0 u).1 ((s.coldPower b P).bound 0 u).1)

private theorem law_split {f : Species.Momentum → ℝ}
    (c : ∀ i, Continuous (fun x => f (i,x))) :
    (∫ y, s.law b P u y * f y ∂Species.μ) =
      integralTest f (activated P (Or.inl rfl) (s.theta b) 0 u) +
      integralTest f (s.gain b P 0 u - Sensors.shift P • u) := by
  rw [(a.law b 0 c).2,(a.combined b 0 c).2,(a.reaction b 0 c).2,(a.gain b 0 c).2]
  ring

theorem law_charge (e : ℝ) :
    (∫ y, s.law b P u y * charges e y.1 ∂Species.μ) = 0 := by
  let f : Species.Momentum → ℝ := fun y => charges e y.1
  have c (i : Fin 6) : Continuous (fun x => f (i,x)) := continuous_const
  rw [law_split b a (f:=f) c, transfer_const b a f c (2*e) (-e)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),add_zero]
  exact activated_charge P (Or.inl rfl) (s.theta b) e 0 u

theorem law_inventory :
    (∫ y, s.law b P u y * weight y ∂Species.μ) ≤ 3899 * P.rate := by
  rw [law_split b a (f:=weight) weight_cont]
  exact (add_le_of_nonpos_right (transfer_inventory b a)).trans
    (activated_inventory P u (s.theta b) 0)

end Kinetic
end PlasmaLean.Circular.Construction.Flow.Persist.Planar
