/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import TauCeti.MeasureTheory.Function.Lp.Deriv
public import PlasmaLean.Design.CircularMovingGraphRelIsotropicPacket

/-! # Classical traces from the measured collision orbit -/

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


variable {b : Calibrated} {s : Sensors} {P : Parameters} {Q : ℝ}
    {u : Fin 6 → Space → ℝ} {V : ℝ → Cell}

open Rel.Kernel.Local.Reaction (species_ae all_species_ae)

variable {i : Fin 6} {Y : ℝ → Space → ℝ}

theorem Packet.deriv (h : Packet V i Y) (r : Track b s P Q u V)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 10) :
    ∀ᵐ x, flow b s P V t (i,x) =
      fderiv ℝ (Function.uncurry Y) (t,x) (1,0) := by
  have d := (slot i).hasFDerivAt.comp_hasDerivAt t (r.deriv t ht)
  refine (slot_ae i (flow b s P V t)).symm.trans
    (TauCeti.ae_eq_of_hasDerivAt_Lp (f:=Y)
      (f':=fun s x => fderiv ℝ (Function.uncurry Y) (s,x) (1,0)) d ?_ ?_)
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (slot_ae i (V s)).trans (h.ae s (Ioo_subset_Icc_self hs))
  refine ae_of_all _ fun x => ?_
  have j : HasDerivAt (fun z : ℝ => (z,x)) (1,0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const _ _)
  exact (h.smooth.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t j

theorem assemble {a : Rel.Kernel.Preparation} {L : ℝ} (r : Track a.p s P Q u V)
    (p : 0 ≤ Q) (le : Q ≤ L)
    (w : ∀ i, ∃ F, Packet V i F ∧ Invariant F) :
    ∃ F, ReferenceCell a s P 10 L F V ∧ (∀ i x, F i (0,x) = u i x) ∧
      ∀ i t, t ∈ Icc (0:ℝ) 10 → ∀ x, Q < ‖x‖ → F i (t,x) = 0 := by
  choose Y h g using w
  choose Z j k v using fun i => (h i).present r p (g i)
  let F := fun i => Function.uncurry (Z i)
  refine ⟨F,⟨fun i => (j i).smooth,k,v,?_,?_,?_,?_⟩,
    fun i x => congrFun ((j i).init r) x,?_⟩
  · intro t ht
    exact all_species_ae fun i => (j i).ae t ht
  · intro t ht
    have c (i : Fin 6) : ∀ᵐ x, dt F t (i,x) = flow a.p s P V t (i,x) :=
      ((j i).deriv r ht).mono fun _ e => e.symm
    filter_upwards [all_species_ae (P:=fun y => dt F t y = flow a.p s P V t y) c,
      Lp.coeFn_sub (incoming a.p s P t (V t)) ((P.loss+shift P) • V t),
      Lp.coeFn_smul (P.loss+shift P) (V t)] with y d e f
    rw [d,flow,e,Pi.sub_apply,f,Pi.smul_apply,smul_eq_mul,incoming]
  · exact fun t ht => box_square (r.box t ht)
  · intro t ht
    filter_upwards [r.cap t ht] with y e g
    exact e fun h => g (closedBall_subset_closedBall le h)
  exact fun i t ht x hx => (j i).off r t ht x fun e =>
    hx.not_ge (mem_closedBall_zero_iff.mp e)

end Isotropic
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
