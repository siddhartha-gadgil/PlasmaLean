/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedCone
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRotateIntegral

/-! # Ordinary and inverse-square discrepancy moments in the rotated frame -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Column Column.Sheet
open Column.Change.Wedge
variable {T L C t : ℝ} {α : Fin 6 → ℝ} {m ν : Fin 6 → Remove.Domain → ℝ}
    {u : Coordinates} {D : Set Space} {F Q : Slots ℝ} {G : Slots Space}

def pulled (u : Coordinates) (m : Fin 6 → Remove.Domain → ℝ) : Slots ℝ :=
  fun i y => m i (Rotate.change u y)

def plain (F : Slots ℝ) (L : ℝ) (x : Spacetime) :=
  ∑ i, ∫ p in closedBall (0:Space) L, |F i (x,p)|

def sharp (F : Slots ℝ) (α : Fin 6 → ℝ) (L : ℝ) (x : Spacetime) :=
  ∑ i, ∫ p in closedBall (0:Space) L, |F i (x,p)| * price α i p

theorem moment_le (u : Coordinates) (w : Packet.Discrepancy T L C m) (h : Packet.Weight ν)
    (x : Spacetime) (hx : x.fst ∈ Ioc 0 T) (V : Slots ℝ)
    (p : ∀ i, ∀ᵐ z ∂volume.restrict (closedBall (0:Space) L), 0 ≤ V i (x,z) ∧
      V i (x,z) ≤ pulled u ν i (x,z) * pulled u m i (x,z)) :
    (∑ i, ∫ z in closedBall (0:Space) L, V i (x,z)) ≤ lift u (Packet.boxOf w h) x := by
  let y := u.O (x.snd-u.origin)
  change _ ≤ (Packet.boxOf w h).val x.fst (y 2) (lateral y)
  rw [Packet.val_eq,Packet.density]
  refine Finset.sum_le_sum fun i _ => ?_
  let g := fun z => Packet.weighted T m ν i (x.fst,y,z)
  have e : (∫ z, g z) = ∫ z, g (u.O z) :=
    (u.O.measurePreserving.integral_comp u.O.toMeasurableEquiv.measurableEmbedding g).symm
  erw [e]
  have j : Integrable (fun z => g (u.O z)) :=
    u.O.measurePreserving.integrable_comp_of_integrable (w.fiber h i x.fst y)
  refine le_trans ?_ (integral_mono_measure (Measure.restrict_le_self (s:=closedBall (0:Space) L))
    (ae_of_all _ fun z => w.nonneg h i (x.fst,y,u.O z)) j)
  apply integral_mono_of_nonneg ((p i).mono fun z hz => hz.1) j.restrict
  filter_upwards [p i] with z hz
  change V i (x,z) ≤ ν i (x.fst,y,u.O z) * Packet.phase T m i (x.fst,y,u.O z)
  rw [Packet.phase_eq m i (x.fst,y,u.O z) hx]
  exact hz.2

theorem moments (u : Coordinates) (w : Packet.Discrepancy T L C m)
    (x : Spacetime) (hx : x.fst ∈ Ioc 0 T)
    (p : ∀ i, ∀ᵐ z ∂volume.restrict (closedBall (0:Space) L),
      |F i (x,z)| ≤ pulled u m i (x,z)) (α : Fin 6 → ℝ) :
    plain F L x ≤ lift u (Packet.ordinary w) x ∧
    sharp F α L x ≤ lift u (Packet.activeSingular w α) x := by
  constructor
  · refine moment_le u w Packet.one_weight x hx (fun i y => |F i y|) ?_
    exact fun i => (p i).mono fun z hz => ⟨abs_nonneg _,by
      change _ ≤ 1 * _
      rwa [one_mul]⟩
  refine moment_le u w (Packet.singular_weight α) x hx
    (fun i y => |F i y| * price α i y.2) ?_
  intro i
  filter_upwards [p i] with z hz
  refine ⟨mul_nonneg (abs_nonneg _) (price_nonneg ..),?_⟩
  have e : pulled u (Packet.singular α) i (x,z) = price α i z := by
    change (if 0 < α i then 1 / ‖u.O z‖ ^ 2 else 0) = _
    rw [u.O.norm_map]
    rfl
  rw [e,mul_comm]
  exact mul_le_mul_of_nonneg_left hz (price_nonneg ..)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
