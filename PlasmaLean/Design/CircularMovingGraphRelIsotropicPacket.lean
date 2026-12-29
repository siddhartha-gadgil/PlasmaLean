/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelIsotropicTrack

/-! # Unclipped profiles and all-time representatives on the closed pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


open scoped ENNReal
namespace Isotropic
open Pulse.Exterior RelBackground Column Pulse.Discrepancy.Exterior


open Rel.Kernel.Local.Reaction (species_ae all_species_ae)

structure Packet (V : ℝ → Cell) (i : Fin 6) (Y : ℝ → Space → ℝ) : Prop where
  smooth : ContDiff ℝ 1 (Function.uncurry Y)
  ae : ∀ t ∈ Icc (0:ℝ) 10, (fun x => V t (i,x)) =ᵐ[volume] Y t

variable {b : Calibrated} {s : Sensors} {P : Parameters} {Q : ℝ}
    {u : Fin 6 → Space → ℝ} {V : ℝ → Cell}

variable {i : Fin 6} {Y : ℝ → Space → ℝ}

theorem Packet.cts (h : Packet V i Y) (t : ℝ) : Continuous (Y t) :=
  h.smooth.continuous.comp (continuous_const.prodMk continuous_id)

theorem Packet.init (h : Packet V i Y) (r : Track b s P Q u V) :
    Y 0 = u i :=
  Measure.eq_of_ae_eq ((h.ae 0 (by norm_num)).symm.trans (show (fun x => V 0 (i,x)) =ᵐ[volume] u i from r.initial i))
    (h.cts 0) (r.smooth i).continuous

theorem Packet.off (h : Packet V i Y) (r : Track b s P Q u V)
    (t : ℝ) (ht : t ∈ Icc 0 10) :
    ∀ x ∉ closedBall (0:Space) Q, Y t x = 0 := by
  let D := (closedBall (0:Space) Q)ᶜ
  have a : Y t =ᵐ[volume.restrict D] 0 := by
    apply (ae_restrict_iff' measurableSet_closedBall.compl).mpr
    filter_upwards [h.ae t ht,species_ae (r.cap t ht) i] with x e f z
    rw [←e]
    exact f z
  have g : IsOpen D := isClosed_closedBall.isOpen_compl
  exact fun x hx => Measure.eqOn_of_ae_eq a (h.cts t).continuousOn continuous_const.continuousOn
    (by rw [g.interior_eq]; exact subset_closure) (show x ∈ D from hx)

theorem Packet.population (h : Packet V i Y) (r : Track b s P Q u V)
    (t : ℝ) (ht : t ∈ Icc 0 10) : Rel.Kernel.Local.Population volume (Y t) := by
  refine ⟨(h.cts t).measurable, ?_, (slotInt i (V t)).congr (h.ae t ht)⟩
  filter_upwards [h.ae t ht,species_ae (r.box t ht) i] with x e f
  rw [← e]
  exact f.1

theorem Track.solve_slot (r : Track b s P Q u V) {A L : ℝ → Space → ℝ}
    (a : Regular A) (l : Regular L)
    (e : ∀ t ∈ Ioo (0:ℝ) 10,
      ∀ᵐ x, flow b s P V t (i,x) = A t x - L t x * V t (i,x)) :
    Packet V i (linear A L (u i)) :=
  ⟨linear_smooth a l (r.smooth i),
    linear_agrees a l (r.smooth i) r.cont r.deriv e (r.initial i)⟩

theorem Packet.present (h : Packet V i Y) (r : Track b s P Q u V) (p : 0 ≤ Q)
    (a : Invariant Y) :
    ∃ F : ℝ → Space → ℝ, Packet V i F ∧ HasCompactSupport (Function.uncurry F) ∧
      (∀ t x y, ‖x‖ = ‖y‖ → F t x = F t y) := by
  let χ : ContDiffBump (0:Space) := ⟨Q+1,Q+2,by linarith,by linarith⟩
  let Z := fun t x => χ x * Y t x
  have e (t : ℝ) (ht : t ∈ Icc 0 10) : Z t = Y t := by
    funext x
    by_cases m : x ∈ closedBall (0:Space) Q
    · have n := χ.one_of_mem_closedBall (closedBall_subset_closedBall
        (show Q ≤ χ.rIn by change Q ≤ Q+1; linarith) m)
      simp only [Z,n,one_mul]
    simp only [Z,h.off r t ht x m,mul_zero]
  obtain ⟨F,d,k,w,g⟩ := extend_ten (F:=Z)
    ((χ.contDiff.comp contDiff_snd).mul h.smooth) χ.hasCompactSupport.isCompact
    (fun _ x hx => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hx) _)
    (fun t ht => by rw [e t ht]; exact a t ht)
  exact ⟨F,⟨d, fun t ht => by rw [g t ht,e t ht]; exact h.ae t ht⟩,k,w⟩

end Isotropic
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
