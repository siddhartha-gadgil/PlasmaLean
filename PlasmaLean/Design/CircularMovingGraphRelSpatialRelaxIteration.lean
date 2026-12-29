/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxBarrier

/-! # Finite descent for momentum-dependent scattering rates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

/-- F n is the current moment after multiplication by the nth power
of a radial factor between zero and ρ. The residual C n can depend on
the test. It must be independent of the scattering strength κ. -/
structure Moments (F D : ℕ → ℝ → ℝ) (κ ρ A W : ℝ) (C : ℕ → ℝ) : Prop where
  balance : ∀ n, Balance (F n) (D n)
  initial : ∀ n, F n 0 = 0
  size : ∀ n, ∀ t ∈ Icc (0:ℝ) 10, |F n t| ≤ A * ρ^n * W
  error : ∀ n, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 10),
    |D n s + κ * (F n s - F (n+1) s)| ≤ C n * W

variable {F D : ℕ → ℝ → ℝ} {κ ρ A W : ℝ} {C : ℕ → ℝ}

theorem Moments.iterate (h : Moments F D κ ρ A W C)
    (pk : 0 < κ) (pr : 0 ≤ ρ) (pa : 0 ≤ A) (pw : 0 ≤ W) (pc : ∀ n, 0 ≤ C n)
    (n j : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10) :
    |F j t| ≤ (A * ρ^(j+n) + (∑ l ∈ Finset.range n, C (l+j)) / κ) * W := by
  induction n generalizing j t with
  | zero => simpa using h.size j t ht
  | succ n ih =>
    have step := (h.balance j).damp (G:=F (j+1))
      (A:=(A * ρ^(j+1+n) + (∑ l ∈ Finset.range n, C (l+(j+1))) / κ) * W)
      (B:=C j / κ * W) (κ:=κ)
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_add,show j + n.succ = j + 1 + n by omega,
      show ∀ l, l + 1 + j = l + (j+1) by intro; omega,add_div,← add_assoc,add_mul]
    refine (step ?_ pk.le (ih (j+1)) ?_ ht).trans (le_of_eq ?_)
    · rw [h.initial,abs_zero]
      have := pc j
      have : 0 ≤ ∑ l ∈ Finset.range n, C (l+(j+1)) :=
        Finset.sum_nonneg (fun _ _ => pc _)
      positivity
    · filter_upwards [h.error j] with s k
      exact k.trans (le_of_eq (by field_simp))
    ring

/-- A finite number of radial weights suffices for each tolerance.
No summability hypothesis is needed on the residual costs. -/
theorem threshold (pr : 0 ≤ ρ) (sr : ρ < 1) (pa : 0 ≤ A) (pc : ∀ n, 0 ≤ C n)
    {δ : ℝ} (pd : 0 < δ) :
    ∃ B, 0 < B ∧ ∀ {F D : ℕ → ℝ → ℝ} {κ W : ℝ}, B ≤ κ → 0 ≤ W →
      Moments F D κ ρ A W C →
      ∀ t ∈ Icc (0:ℝ) 10, |F 0 t| ≤ δ * W := by
  have m : Tendsto (fun n : ℕ => A * ρ^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one pr sr).const_mul A
  obtain ⟨n,k⟩ := (m.eventually (gt_mem_nhds (half_pos pd))).exists
  let S := ∑ l ∈ Finset.range n, C l
  have ps : 0 ≤ S := Finset.sum_nonneg fun _ _ => pc _
  refine ⟨S/(δ/2) + 1,by positivity,?_⟩
  intro F D κ W g w h t ht
  have p : 0 < κ := lt_of_lt_of_le (by positivity) g
  have e : S / κ ≤ δ/2 := by
    rw [div_le_iff₀ p,mul_comm]
    exact (div_le_iff₀ (half_pos pd)).mp (by linarith)
  apply (h.iterate p pr pa w pc n 0 t ht).trans
  simp only [zero_add,add_zero]
  apply mul_le_mul_of_nonneg_right _ w
  change A * ρ^n < δ/2 at k
  change A * ρ^n + S / κ ≤ δ
  linarith

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
