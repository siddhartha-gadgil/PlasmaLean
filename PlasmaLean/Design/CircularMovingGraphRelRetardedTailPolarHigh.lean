/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailPolarAggregate
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyHighCone

/-! # Small physical high momentum probes along a translated subsequence -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Tail
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet MaxwellGroup.Kirchhoff Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Discrepancy.Uniform Discrepancy.Comparison Rel.Kernel.Local.Reaction
open GraphMetric.SheetRun Rel.Transfer

variable {τ S L A C : ℝ} {t : ℕ → ℝ} {f : ℕ → ℝ → Total}
    {G : Fin 6 → ℕ → Spacetime → Space → ℝ} {b : ℕ → Space} {z ι : ℕ → ℕ}
    {s : Sensors} {P : Parameters} {g : Fin 6 → Spacetime → Space → ℝ}

theorem high_scan (sample : Sample t f S L C b s P G z g)
    (short : τ < S) (mono : StrictMono ι)
    (high : High τ L A (ball 0 3) t G b z ι)
    {k : ℕ → MaxwellGroup.Kernel} {δ : ℕ → ℝ}
    (unit : ∀ n, (k n).UnitAt (δ n)) (small : Tendsto δ atTop (𝓝 0))
    (η : ℝ) (pη : 0 < η) :
    ∀ᶠ n in atTop, ∀ᵐ t' ∂volume.restrict (Icc 0 τ),
      ∀ y : Space, ‖y-b (z (ι n))‖ ≤ 1 →
        scan A (f (z (ι n))) (doubled (k (z (ι n))) y) t' ≤ η := by
  let B := |s.v.M|
  have p : 0 ≤ B := abs_nonneg _
  let J := 6*boundAt L B
  have j : 0 ≤ J := by unfold J boundAt; positivity
  let d := (η/2)/(sphereLaw.real univ * J + 1)
  have pd : 0 < d := by unfold d; positivity
  have v : sphereLaw.real univ * (J*d) ≤ η/2 := by
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) pd.le).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  let ε := (η/2)*d^2/6
  have pe : 0 < ε := by unfold ε; positivity
  have u : 6*ε/d^2 = η/2 := by unfold ε; field_simp
  have e := (sample.mono.comp mono).tendsto_atTop
  filter_upwards [e.eventually (sample.reach τ short),e.eventually
    (small.eventually (ge_mem_nhds zero_lt_one)),eventually_all.mpr (fun i => high i ε pe)]
    with n hn dn an
  let X := fun i => aligned t G b z i (ι n)
  have box (i) : ∀ᵐ y ∂Discrepancy.phase τ L, X i y.1 y.2 ∈ Icc 0 B := by
    have sb : Discrepancy.phase τ L ≤ Discrepancy.phase S L :=
      Measure.prod_mono (Measure.restrict_mono (show Pulse.slab τ ⊆ Pulse.slab S from
        fun _ l => Ioo_subset_Ioo_right short.le l) le_rfl) le_rfl
    filter_upwards [ae_mono sb (sample.observations.box i (ι n))] with y hy
    exact ⟨hy.1,hy.2.trans (le_abs_self _)⟩
  have m (i) : Measurable (Function.uncurry (X i)) := sample.observations.joint i (ι n)
  have l := aggregate_ae (A:=A) (ε:=ε) p m box an
  have a := read_rep (b (z (ι n))) (F:=fun i => during (t (z (ι n))) (G i (z (ι n))))
    (fun i => rep_during (sample.represents i (z (ι n))))
  have r := mass_ae (A:=A) p box (fun t' ht =>
    sample.cap (z (ι n)) t' (Icc_subset_Icc_right hn ht))
    (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hn) le_rfl) a)
  filter_upwards [l,ae_restrict_mem measurableSet_Icc] with t' lt ht y hy
  refine (scan_doubled _ ht.1 pd j (unit _) dn hy (aggregate_meas m) (aggregate_bound p)
    (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) r) lt).trans ?_
  rw [u]
  exact (add_le_add v le_rfl).trans_eq (add_halves η)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Tail
