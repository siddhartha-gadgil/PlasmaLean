/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeakLine
public import PlasmaLean.Design.CircularMovingGraphRelCapSample
public import PlasmaLean.Design.CircularMovingGraphPlanarWork

/-! # Weak convergence of actual fourfold signals to the descended kinetic current -/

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
open Cone
open Average (Spacetime)
open Kernel.Local.Reaction
open scoped RealInnerProductSpace

variable {T ρ M N P δ h : ℕ → ℝ} {R W b Z e C L S : ℝ}
    {G : ℕ → ℝ → Cell → Cell} {a : ∀ n, Source (charges e) (T n) (ρ n) (M n) (N n) (P n) (G n)}
    {rate : Fin 6 → ℝ → ℝ} {hr : ∀ i, Measurable (rate i)}
    {p : ∀ n, 0 ≤ T n} {k : ℕ → MaxwellGroup.Kernel} {D : ℕ → Field}
    {x₀ : ℕ → Total} {u₀ : ℕ → MaxwellGroup.State} {u : ∀ n, History (T n)}
    {f : ℕ → ℝ → Total} {g : Fin 6 → Spacetime → Space → ℝ}

theorem weak_signal
    (r : ∀ n, Model masses (charges e) masses_pos (k n) (p n) (D n) axis W
      (ρ n+(δ n)⁻¹) (M n) (N n) (P n) R ((a n).gain hr (δ n)) (x₀ n) (u₀ n) (u n) (f n))
    (sl : ∀ n, Slab axis (T n) b W (x₀ n) (u₀ n) (D n))
    (unit : ∀ n, (k n).UnitAt (h n)) (small : ∀ n, h n ≤ 1)
    (shrink : Tendsto h atTop (𝓝 0)) (pd : ∀ n, 0 < δ n)
    (pz : 0 ≤ Z) (large : ∀ n, Z+10+2*T n ≤ b)
    (off : ∀ n, ∀ᵐ z ∂ν, z.1 ∉ band axis R Z → x₀ n z = 0)
    (pc : 0 ≤ C)
    (reach : ∀ t ∈ Ico 0 S, ∀ᶠ n in atTop, ∀ s ∈ Icc 0 t,
      s ∈ Icc 0 (T n) ∧ Box C (f n s) ∧
      ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f n s z = 0)
    (raw : ∀ᵐ s ∂volume.restrict (Ioc 0 S), ∀ᵐ x : Space,
      Tendsto (fun n => current masses (charges e) masses_pos (f n s) x) atTop
      (𝓝 (Pulse.sourceMoment masses (charges e) L g s x)))
    (sym : Symmetric S b L g) (box : ∀ i, Pulse.LimitBox C (g i)) :
    WeakCurrent (fun n => (r n).signal) (Planar.Kinetic.current e L (linePhase b g)) S := by
  have d := linePhase_box (b:=b) box
  have v := d.bounded e L
  apply weak_of_line (A:=signalBound (charges e) C L) (fun n => (r n).signal_cont) v
  · intro t ht
    filter_upwards [reach t ht] with n hn s hs y
    exact (r n).signal_bound (unit n) pc (hn s ⟨hs.1.le,hs.2⟩).2.1
      (hn s ⟨hs.1.le,hs.2⟩).2.2 y
  have active : ∀ᵐ s ∂volume.restrict (Ioc 0 S), s ∈ Ico 0 S := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hs => ⟨hs.1.le,hs.2⟩
  filter_upwards [active,raw,Measure.ae_ae_of_ae_prod (sym.cells box)] with s hs w y j ψ c cp
  let U := fun n => current masses (charges e) masses_pos (f n s)
  have z := (reach s hs).mono fun n hn => hn s ⟨hs.1,le_rfl⟩
  have l : Tendsto (fun n => 4*h n) atTop (𝓝 0) := by simpa using shrink.const_mul 4
  refine line_limit (fun n => four_bump (unit n)) l c cp
    (U:=fun n x => read j (U n x)) (fun n => (read j).integrable_comp (L1.integrable_coeFn _))
    (A:=‖read j‖ * CapLocal.ceiling (charges e) C L) ?_ ?_ ?_ ?_ ?_
  · filter_upwards [z] with n q
    filter_upwards [CapLocal.bounded_moments masses (charges e) masses_pos q.2.1 q.2.2] with x a
    exact ((read j).le_opNorm _).trans (mul_le_mul_of_nonneg_left a.2 (norm_nonneg _))
  · have ev : ∀ᶠ n in atTop, ∀ᵐ x : Space, b-2 < |x 2| → U n x = 0 := by
      filter_upwards [z] with n q
      filter_upwards [((r n).normal (pd n) (off n) pz axis_norm q.1).2] with x n' u
      apply n'
      rw [show ⟪x,axis⟫ = x 2 by simp [axis,coord,PiLp.inner_apply] ]
      linarith [q.1.2,large n,p n]
    obtain ⟨I,hI⟩ := eventually_atTop.mp ev
    filter_upwards [w,y,ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun h : I ≤ n => hI n h))] with x wx yx ex lat
    by_cases a : |x 2| ≤ b-2
    · have u := yx ⟨lat,a⟩
      unfold Planar.Kinetic.flow
      rw [u]
      exact (read j).continuous.continuousAt.tendsto.comp wx
    have zero : Planar.Kinetic.flow e L (linePhase b g) (s,x 2) = 0 := by
      unfold Planar.Kinetic.flow
      rw [linePhase_zero (not_le.mp a)]
      apply integral_eq_zero_of_ae
      filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with y eq
      rw [eq,Pi.zero_apply,zero_smul]
      rfl
    rw [zero,map_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop I] with n hn
    rw [ex n hn (not_le.mp a),map_zero]
    rfl
  · exact ⟨(v j).1.comp (measurable_const.prodMk measurable_id),(v j).2.imp fun _ l _ => l _⟩
  · intro n
    exact (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.comp
      ((r n).signal_cont.comp (continuous_const.prodMk continuous_id))
  filter_upwards [z] with n hn
  exact fun x hx => (sl n).signal_disk (unit n) (small n) (pd n) (r n) hn.1 pz (large n) (off n) x hx j

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
