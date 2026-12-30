/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltJets

/-! # Weighted coefficient bounds -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

def ControlledAt (r : ℝ) (g : ℕ → ℝ → ℝ) : Prop :=
  ∃ M ≥ (0:ℝ), ∀ n : ℕ, ∀ z ∈ Icc (-1:ℝ) 1, r^n * |g n z| ≤ M

variable {r : ℝ} {a b : ℕ → ℝ → ℝ}

theorem ControlledAt.add (p : 0 ≤ r) (h : ControlledAt r a) (g : ControlledAt r b) :
    ControlledAt r (fun n z => a n z + b n z) := by
  obtain ⟨M,m,f⟩ := h
  obtain ⟨N,n,y⟩ := g
  refine ⟨M+N,by positivity,fun j z hz => ?_⟩
  exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg p j)).trans
    (by rw [mul_add]; exact add_le_add (f j z hz) (y j z hz))

theorem ControlledAt.mul (p : 0 ≤ r) (h : ControlledAt r a) (f : ℝ → ℝ) (c : Continuous f) :
    ControlledAt r (fun n z => f z * a n z) := by
  obtain ⟨M,m,d⟩ := h
  obtain ⟨N,e⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn c.continuousOn
  refine ⟨|N| * M,by positivity,fun j z hz => ?_⟩
  rw [abs_mul,mul_left_comm]
  exact mul_le_mul ((e z hz).trans (le_abs_self N)) (d j z hz)
    (by positivity) (by positivity)

theorem ControlledAt.later (p : 0 < r) (h : ControlledAt r a) :
    ControlledAt r (fun n z => a (n+1) z) := by
  obtain ⟨M,m,d⟩ := h
  refine ⟨M/r,by positivity,fun j z hz => (le_div_iff₀ p).mpr ?_⟩
  rw [mul_right_comm,← pow_succ]
  exact d _ z hz

theorem ControlledAt.step (p : r ∈ Ioo (0:ℝ) 1) (c : Continuous (a 0))
    (h : ControlledAt r b) (eq : ∀ n z, a (n+1) z = z * a n z + b n z) :
    ControlledAt r a := by
  have pr := p.1
  have qr := p.2
  obtain ⟨M,m,d⟩ := h
  obtain ⟨N,e⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn c.continuousOn
  let C := max |N| (M/(1-r))
  have u : M ≤ C*(1-r) := (div_le_iff₀ (sub_pos.mpr qr)).mp (le_max_right _ _)
  refine ⟨C,(abs_nonneg N).trans (le_max_left _ _),?_⟩
  intro n z hz
  induction n with
  | zero =>
    rw [pow_zero,one_mul]
    exact (e _ hz).trans ((le_abs_self _).trans (le_max_left _ _))
  | succ n ih =>
    rw [eq]
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg pr.le _)).trans
    rw [pow_succ',mul_assoc,mul_add,abs_mul,mul_left_comm (r^n)]
    have v := mul_le_of_le_one_left (by positivity : 0 ≤ r^n * |a n z|) (abs_le.mpr hz)
    have l := mul_le_mul_of_nonneg_left (add_le_add (v.trans ih) (d n z hz)) pr.le
    exact l.trans (by nlinarith [mul_le_of_le_one_left m qr.le])

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
