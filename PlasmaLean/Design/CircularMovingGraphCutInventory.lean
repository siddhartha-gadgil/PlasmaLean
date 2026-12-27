/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutProfileLimit

/-! # Comparison of occupied and measured extensive quantities on nested cuts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace Cuts

open Burn.Operating Bath.Burn Bath.Burn.Retain
variable {A O W B E : Set Space} {c C M L : ℝ} {U : ℝ → Set Space}


variable {r a b : ℝ} {bad D : Set Space} {f : Space → ℝ}

def occupied (O E : Set Space) := volume.real O / volume.real E

theorem Nested.occupied_mem (n : Nested A O E B U) :
    occupied O E ∈ Ioc n.geometry.θ 1 :=
  ⟨div_lt_div_of_pos_right n.middle n.geometry.pos,
    ((div_lt_one n.geometry.pos).mpr n.outer).le⟩

theorem Nested.occupied_cut (n : Nested A O E B U) :
    occupied O E ∈ Icc (0:ℝ) 1 :=
  ⟨n.geometry.inner.le.trans n.occupied_mem.1.le,n.occupied_mem.2⟩

theorem Nested.sub_E (n : Nested A O E B U) (hr : r ∈ Icc (0:ℝ) 1) : U r ⊆ E :=
  (n.mono hr (right_mem_Icc.mpr zero_le_one) hr.2).trans n.last.subset

theorem Nested.reg_E (n : Nested A O E B U) : Regular E :=
  n.last ▸ n.reg _ (right_mem_Icc.mpr zero_le_one)

theorem Nested.reg_A (n : Nested A O E B U) : Regular A := by
  have e : U n.geometry.θ = A := n.first
  exact e ▸ n.reg _ n.first_mem

theorem Nested.reg_O (n : Nested A O E B U) : Regular O :=
  n.second ▸ n.reg _ n.occupied_cut

theorem Nested.sub_O (n : Nested A O E B U) : O ⊆ E :=
  n.second.symm.subset.trans (n.sub_E n.occupied_cut)

open scoped Classical

/-- The extrapolated shell includes the empty collar. Both input values
are per initial electron. -/
def nominal (A : Set Space) (a b : ℝ) : Space → ℝ :=
  A.piecewise (fun _ => 10^20*a) (fun _ => 9*10^19*b)

theorem Nested.nominal_integral (n : Nested A O E B U) (hr : r ∈ Icc (0:ℝ) 1)
    (a b : ℝ) : (∫ x in U r, nominal A a b x) =
    n.geometry.core r*a + n.geometry.shell r*b := by
  have m := n.reg_A.op.measurableSet
  have fm : volume (U r) ≠ ⊤ := (n.reg _ hr).bd.measure_lt_top.ne
  have h : ∀ s, volume.restrict (U r) s ≠ ⊤ := fun s =>
    ne_of_lt ((measure_mono (subset_univ s)).trans_lt (by simpa using lt_top_iff_ne_top.mpr fm))
  rw [nominal,integral_piecewise m (integrableOn_const (h _)) (integrableOn_const (h _)),
    Measure.restrict_restrict m,Measure.restrict_restrict m.compl,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,
    inter_comm A,inter_comm Aᶜ,← sdiff_eq,(n.design_counts hr).1,(n.design_counts hr).2]
  ring

/-- A single measured density, with the two reference values prescribed
only off a common exceptional set. Outside both occupied regions its
reference value is zero. -/
structure CellDensity (A O E bad : Set Space) (a b M : ℝ) (f : Space → ℝ) : Prop where
  meas : Measurable f
  bound : ∀ᵐ x ∂volume.restrict E, ‖f x‖ ≤ M
  first : ‖10^20*a‖ ≤ M
  second : ‖9*10^19*b‖ ≤ M
  match_off : ∀ᵐ x ∂volume.restrict (E \ bad), f x = O.indicator (nominal A a b) x

theorem localized {g : Space → ℝ} (md : MeasurableSet D) (fin : volume D ≠ ⊤)
    (mb : MeasurableSet bad) (mf : Measurable f) (mg : Measurable g)
    (bf : ∀ᵐ x ∂volume.restrict D, ‖f x‖ ≤ M)
    (bg : ∀ᵐ x ∂volume.restrict D, ‖g x‖ ≤ M)
    (eq : ∀ᵐ x ∂volume.restrict (D \ bad), f x = g x) :
    |(∫ x in D, f x) - ∫ x in D, g x| ≤ 2*M*volume.real (D ∩ bad) := by
  have i := IntegrableOn.of_bound (lt_top_iff_ne_top.mpr fin) mf.aestronglyMeasurable M bf
  have j := IntegrableOn.of_bound (lt_top_iff_ne_top.mpr fin) mg.aestronglyMeasurable M bg
  have h : ∀ᵐ x ∂volume.restrict D, ‖f x - g x‖ ≤ bad.indicator (fun _ => 2*M) x := by
    have y := (ae_restrict_iff' (md.diff mb)).mp eq
    filter_upwards [bf,bg,ae_restrict_mem md,ae_restrict_of_ae y] with x hx gx dx yx
    by_cases w : x ∈ bad
    · rw [indicator_of_mem w]
      exact (norm_sub_le _ _).trans (by linarith)
    rw [indicator_of_notMem w,yx ⟨dx,w⟩,sub_self,norm_zero]
  have k : IntegrableOn (bad.indicator (fun _ => 2*M)) D :=
    (integrableOn_const fin).indicator mb
  rw [← Real.norm_eq_abs,← integral_sub i j]
  refine (norm_integral_le_of_norm_le k h).trans ?_
  rw [setIntegral_indicator mb,setIntegral_const,smul_eq_mul,mul_comm]

theorem CellDensity.nominal_bound (p : CellDensity A O E bad a b M f) (x : Space) :
    ‖nominal A a b x‖ ≤ M := by
  by_cases hx : x ∈ A
  · simpa [nominal,Set.piecewise,hx] using p.first
  simpa [nominal,Set.piecewise,hx] using p.second

theorem CellDensity.count_error (p : CellDensity A O E bad a b M f) (n : Nested A O E B U)
    (mb : MeasurableSet bad) (hr : r ∈ Icc (0:ℝ) 1) :
    |(∫ x in U r, f x) - (n.geometry.core r*a+n.geometry.shell r*b)| ≤
      2*M*volume.real (U r ∩ (bad ∪ Oᶜ)) := by
  rw [← n.nominal_integral hr]
  have d := n.reg r hr
  refine localized d.op.measurableSet d.bd.measure_lt_top.ne
    (mb.union n.reg_O.op.measurableSet.compl) p.meas
    (Measurable.piecewise n.reg_A.op.measurableSet measurable_const measurable_const)
    (p.bound.filter_mono (ae_mono (Measure.restrict_mono (n.sub_E hr) le_rfl)))
    (ae_of_all _ p.nominal_bound) ?_
  have v := n.sub_E hr
  have e := (ae_restrict_iff' (n.reg_E.op.measurableSet.diff mb)).mp p.match_off
  filter_upwards [ae_restrict_mem (d.op.measurableSet.diff (mb.union n.reg_O.op.measurableSet.compl)),
    ae_restrict_of_ae e] with x dx y
  rw [y ⟨v dx.1,fun z => dx.2 (.inl z)⟩,indicator_of_mem (by by_contra s; exact dx.2 (.inr s))]

theorem CellDensity.power_error (p : CellDensity A O E bad a b M f) (n : Nested A O E B U)
    (mb : MeasurableSet bad) :
    |(∫ x in E, f x) - (n.geometry.core (occupied O E)*a+n.geometry.shell (occupied O E)*b)| ≤
      2*M*volume.real (E ∩ bad) := by
  have y : U (occupied O E) = O := n.second
  rw [← n.nominal_integral n.occupied_cut,y,← inter_eq_self_of_subset_right n.sub_O,
    ← setIntegral_indicator n.reg_O.op.measurableSet]
  refine localized n.reg_E.op.measurableSet n.reg_E.bd.measure_lt_top.ne mb p.meas
    ((Measurable.piecewise n.reg_A.op.measurableSet measurable_const
      measurable_const).indicator n.reg_O.op.measurableSet) p.bound ?_ p.match_off
  refine ae_of_all _ fun x => ?_
  by_cases hx : x ∈ O
  · rw [indicator_of_mem hx]
    exact p.nominal_bound x
  rw [indicator_of_notMem hx,norm_zero]
  exact (norm_nonneg _).trans p.first

end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
