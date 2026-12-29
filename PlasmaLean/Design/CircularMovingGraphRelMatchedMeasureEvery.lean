/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureTrace
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureCap

/-! # All six species on every closed time slice, including the terminal trace -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Rel.Mild Kernel
open Mild.Pulse Mild.Pulse.Discrepancy.Exterior Mild.Pulse.Exterior
open Mollifier
open scoped Classical
namespace Resolved
variable {τ β c e w Λ Rₘ C K D J₀ r ε L T : ℝ}
  {v : Device τ β} {u : Traces v} {J : Gaps u}
  {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : Ray.MatrixField}
  {a : Profile J x e w Λ Rₘ C K D S}
  {b z : Space} {Y : Pulse.Exterior.Profile}
open Rel.Kernel.Local.Reaction
open Rel.Transfer.Sensors (shift)
open Flight MaxwellGroup RelJump
variable {P : Rel.Kernel.Local.Reaction.Parameters} {s : Rel.Transfer.Sensors}
  {P₀ R N Q A B δ : ℝ} {k : MaxwellGroup.Kernel}
  {pw : 0 < w} {pl : 0 < Λ} {p : (0:ℝ) ≤ 10}
  {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
  {V : ℝ → Cell}


variable (g : Benchmark v s P 10 L e Y V) (a : Profile J x e w Λ Rₘ C K D S)
variable (m : Solution v pw pl e 10 p P P₀ R N Q L s rate a.data.total 10)
open Average (Spacetime)
open Pulse.Discrepancy
open LaunchCap

open Pulse.Transport Pulse.Every
open Column.Sheet
open Stability (slabMeasure homogeneous slab_finite homogeneous_lp expanded AtTime CellsClose)
variable {D₀ : Set Space} {U : ℝ → Space → Cell}


theorem six (ref : ReferenceCell v.a s P 10 L Y V)
    {D : Set Space} (fd : volume D ≠ ⊤) {t B : ℝ} {f : Phase → ℝ}
    (mf : MemLp f 2 ν) (eq : ∀ᵐ x, ⇑(stateAt L m.g t x) =ᵐ[Species.μ] fun y => f (x,y))
    (est : ∀ i : Fin 6, IntegrableOn (discrepancy a m Y i t) D ∧
      (∫ z in D, discrepancy a m Y i t z) ≤ B) :
    (∫ z, (f z - homogeneous Y t z)^2 ∂slabMeasure D L) ≤ 6 * B := by
  have mm := (mf.restrict (D ×ˢ allSlots L)).sub (homogeneous_lp ref fd t)
  have i := (memLp_two_iff_integrable_sq mm.aestronglyMeasurable).mp mm
  change Integrable (fun z => (f z - homogeneous Y t z)^2) (slabMeasure D L) at i
  rw [expanded] at i ⊢
  rw [integral_prod _ i]
  have u : (∫ z in D, ∑ i, discrepancy a m Y i t z) ≤ 6 * B := by
    rw [integral_finsetSum _ (fun i _ => (est i).1)]
    exact (Finset.sum_le_sum (fun j _ => (est j).2)).trans_eq (by simp)
  refine le_trans (le_of_eq ?_) u
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae eq,i.prod_right_ae] with x hx ix
  rw [integral_prod _ ix,integral_count]
  refine Finset.sum_congr rfl ?_
  intro j _
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (species_ae hx j),slot a m (WithLp.toLp 2 (t,x)) j]
    with p hp hq
  rw [← hp]
  change (cellsOf L m.g (WithLp.toLp 2 (t,x)) (j,p) - _)^2 = _
  rw [hq]
  rfl


theorem every (ref : ReferenceCell v.a s P 10 L Y V)
    {D : Set Space} (md : MeasurableSet D) (fd : volume D ≠ ⊤)
    (h₀ : 0 ≤ P.A+10*N) (sg : Sample.Singular L rate) (tr : Trace a m U)
    (est : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), ∀ i : Fin 6,
      IntegrableOn (discrepancy a m Y i t) D ∧ (∫ z in D, discrepancy a m Y i t z) ≤ B)
    (t : ℝ) (ht : t ∈ Icc 0 10) : AtTime U Y D L (6*B) t := by
  have ii := memLp_one_iff_integrable.mp (env_lp P h₀ (Λ*R+10) L 1)
  have q := env_lp P h₀ (Λ*R+10) L 2
  have c : Continuous (v.H ∘ Dilation.back Λ) := by unfold Dilation.back; exact v.field_continuous.comp (by fun_prop)
  have cb : ∀ φ, Pulse.Test φ → (∀ i, ContDiff ℝ 2 (φ i)) →
      ContinuousOn (functionals a m φ) (Icc 0 10) :=
    fun _ => Every.rhs m.whole p h₀ c.measurable
      ((c.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
      masses_pos m.meas sg
  have ae : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), ∃ f,
      Every.Slice (envelope P (P.A+10*N) (Λ*R+10) L) (functionals a m) t f ∧
      (∫ z, (f z - homogeneous Y t z)^2 ∂slabMeasure D L) ≤ 6*B := by
    filter_upwards [est,ae_mono (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)
      (good m.whole h₀)] with s g hs
    obtain ⟨f,j,e⟩ := hs
    exact ⟨f,j,six a m ref fd (Stability.slice_lp q j) e g⟩
  obtain ⟨f,k,l⟩ := Stability.closed ref md fd ii q cb ae ht
  exact ⟨f,Stability.slice_lp q k,trace_unique a m tr ht ii k,l⟩


end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
