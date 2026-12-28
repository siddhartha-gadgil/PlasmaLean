/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyGradient
public import PlasmaLean.Design.CircularMovingGraphRelRetardedLifetime

/-! # Full real field bounds for retarded observations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump Column.Change Column.Sheet
open Average (Spacetime)
open scoped ENNReal ContDiff

open Transport Retarded

theorem norm_real {u : Fiber} (h : bar u = u) :
    ‖u‖ ≤ ‖readE u‖ + ‖readB u‖ := by
  have re (i : Fin 6) : ‖u i‖ ^ 2 = (u i).re ^ 2 := by
    have a := congrArg (fun z : Fiber => (z i).im) h
    simp only [bar_apply,Complex.conj_im] at a
    rw [Complex.sq_norm,Complex.normSq_apply,show (u i).im = 0 by linarith]
    ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [add_sq]
  simp only [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero,Real.norm_eq_abs,sq_abs,re]
  have n := mul_nonneg (norm_nonneg (readE u)) (norm_nonneg (readB u))
  simp [readE,readB] at n ⊢
  linarith

theorem observe_pair {T C : ℝ} (k : MaxwellGroup.Kernel) (p : 0 ≤ T)
    (u : History T) (D : Flight.Field) (hr : ∀ t, RealState (u t))
    (bg : ∀ t x, ‖D.val t x‖ ≤ C) (t : ℝ) (x : Space) :
    ‖(k.observe (extend p u t) x,D.val t x)‖ ≤ size k p u C t := by
  rw [Prod.norm_def]
  refine max_le ((norm_real (k.observe_real (hr (projIcc 0 T p t)) x)).trans
    ((add_le_add ((observedE k p u t).norm_coe_le_norm x)
      ((observedB k p u t).norm_coe_le_norm x)).trans ?_)) ((bg t x).trans ?_)
  · unfold size
    linarith [abs_nonneg C]
  · unfold size
    linarith [le_abs_self C,norm_nonneg (observedE k p u t),norm_nonneg (observedB k p u t)]

theorem field_ae {μ : Measure Spacetime} {C : ℝ} (pc : 0 ≤ C)
    {U : Spacetime → Values} {Y : ℕ → Spacetime → Values}
    (f : Integrable U μ) (g : ∀ n, Integrable (Y n) μ)
    (lim : Tendsto (fun n => ∫ y, ‖Y n y - U y‖ ∂μ) atTop (𝓝 0))
    (bd : ∀ᶠ n in atTop, ∀ᵐ y ∂μ, ‖Y n y‖ ≤ C) : ∀ᵐ y ∂μ, ‖U y‖ ≤ C := by
  let F (x : Spacetime) := max (‖U x‖ - C) 0
  have p (x) : 0 ≤ F x := le_max_right _ _
  have i : Integrable F μ := f.norm.mono'
    ((f.aestronglyMeasurable.norm.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const)
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (p x)]
      exact max_le (sub_le_self _ pc) (norm_nonneg _))
  have a : (∫ x, F x ∂μ) ≤ 0 := by
    apply ge_of_tendsto lim
    filter_upwards [bd] with n hn
    apply integral_mono_ae i (((g n).sub f).norm)
    filter_upwards [hn] with x hx
    refine max_le ?_ (norm_nonneg _)
    rw [Pi.sub_apply]
    linarith [norm_sub_norm_le (U x) (Y n x), norm_sub_rev (Y n x) (U x)]
  have b := (integral_eq_zero_iff_of_nonneg p i).mp (le_antisymm a (integral_nonneg p))
  filter_upwards [b] with x hx
  exact sub_nonpos.mp ((le_max_left _ _).trans (le_of_eq hx))

open Column Rel.Kernel Rel.Kernel.Local.Reaction
variable (c : Coordinates) {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

theorem gap_ae {A C : ℝ} (pa : A ≤ T) {S : Set Space} (ms : MeasurableSet S)
    {U : Spacetime → Values}
    (bd : ∀ᵐ x ∂volume.restrict (sectionSet A S), ‖U x‖ ≤ C) :
    ∀ᵐ x ∂volume.restrict (sectionSet A S), fieldGap c r U x ≤
      (‖Transport.electric‖ + ‖Transport.magnetic‖) * C + 2 * (D+drivenEnvelope e M P D T par) := by
  filter_upwards [bd,ae_restrict_mem (section_meas A ms)] with x hx hy
  obtain ⟨a,b⟩ := signal_bound r x.fst ⟨hy.1.1.le,hy.1.2.le.trans pa⟩ (c.axial x.snd)
  unfold fieldGap Coordinates.vector
  refine (add_le_add (norm_sub_le ..) (norm_sub_le ..)).trans ?_
  rw [c.O.symm.norm_map,c.O.symm.norm_map]
  linarith [(Transport.electric.le_opNorm (U x)).trans
    (mul_le_mul_of_nonneg_left hx (norm_nonneg _)),
    (Transport.magnetic.le_opNorm (U x)).trans
    (mul_le_mul_of_nonneg_left hx (norm_nonneg _))]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy
