/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySubchain

/-! # Interpolating signed deficits between adjacent selected cuts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

open Cuts
open Bath.Burn.Retain
namespace Balancing


variable {D Z W X : Set Space} {M α β ε : ℝ} {K : Finset Reading}


def Below (D : Set Space) (K : Finset Reading) (M : ℝ) :=
  ∀ f ∈ K, ∀ t ∈ Retain.I, ∀ᵐ z ∂volume.restrict D, f t z ≤ M

def Within (Z : Set Space) (K : Finset Reading) (ε : ℝ) :=
  ∀ f ∈ K, ∀ t ∈ Retain.I, mass Z f t ≤ ε * volume.real Z

theorem filled (h : Anchor W K X) (b : ∀ f ∈ K, Blended W f)
    (bound : Below D K M) (pm : 0 ≤ M) (pz : Regular Z)
    (s : X ⊆ Z) (sub : Z ⊆ D) (dw : D ⊆ W)
    (l : α*volume.real Z ≤ volume.real X) (a : (1-α)*M ≤ ε) :
    Within Z K ε := by
  obtain ⟨γ,p,w⟩ := h.margin
  intro f k t ht
  have j := (b f k).int pz (sub.trans dw) t ht
  have fd : volume Z ≠ ⊤ := pz.bd.measure_lt_top.ne
  have m := integral_mono_ae (j.mono_set (sdiff_subset (t:=X)))
    (integrableOn_const (C:=M) (measure_ne_top_of_subset sdiff_subset fd))
    ((bound f k _ ht).filter_mono (ae_mono (Measure.restrict_mono (sdiff_subset.trans sub) le_rfl)))
  rw [setIntegral_sdiff h.reg.op.measurableSet j s,setIntegral_const,smul_eq_mul,
    measureReal_sdiff s h.reg.op.measurableSet fd] at m
  have y := w f k t ht
  unfold mass at y ⊢
  linarith only [m,p,y,mul_le_mul_of_nonneg_right l pm,
    mul_le_mul_of_nonneg_right a (show 0 ≤ volume.real Z from measureReal_nonneg)]

theorem nested_selection (h : Anchor W K D) (b : ∀ f ∈ K, Blended W f)
    (bound : Below D K M) (pm : 0 ≤ M) (e : 0 < ε) :
    ∃ P, Chain ∅ D P ∧ ∀ Z, P Z → Within Z K ε := by
  have r : ∀ᶠ x : ℝ in 𝓝[>] 0, x*M < ε :=
    (show Continuous (fun x : ℝ => x*M) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa))
  have v : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨x,l,k⟩ := (v.and r).exists
  let α := 1-x
  let β := (1+α)/2
  have a : α ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr l.2,sub_lt_self _ l.1⟩
  have c : β ∈ Ioo α 1 := by unfold β; constructor <;> linarith [a.2]
  have g : (1-α)*M ≤ ε := by unfold α; rw [sub_sub_cancel]; exact k.le
  obtain ⟨U,s⟩ := iterate h b a c
  refine ⟨Between U,s.chain ⟨a.1.trans c.1,c.2⟩,?_⟩
  rintro Z (rfl|⟨n,m⟩)
  · intro f k t _
    simp [mass]
  have y := m.top (s.order (Nat.le_succ n))
  have f := measureReal_mono y (s.anchor n).reg.bd.measure_lt_top.ne (μ:=volume)
  exact filled (s.anchor (n+1)) b bound pm (m.regular (s.anchor _).reg (s.anchor _).reg) m.base
    (y.trans (s.sub n)) h.sub ((mul_le_mul_of_nonneg_left f a.1.le).trans (s.lower n)) g

end Balancing

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
