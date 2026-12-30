/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureFields

/-! # A uniform cap for the discrepancy even at the two interfaces -/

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


theorem error_nonneg (i : Fin 6) (t : ℝ) (z : Space) :
    0 ≤ discrepancy a m Y i t z := integral_nonneg fun _ => sq_nonneg _

theorem error_cap (ref : ReferenceCell v.a s P 10 L Y V) (N : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {w Λ Rₘ C K D : ℝ} {S : Ray.MatrixField}
    {pw : 0 < w} {pl : 0 < Λ} {e P₀ R Q : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {pt : (0:ℝ) ≤ 10} (a : Profile J x e w Λ Rₘ C K D S)
    (m : Solution v pw pl e 10 pt P P₀ R N Q L s rate a.data.total 10)
    (i : Fin 6) (t : ℝ), Measurable (discrepancy a m Y i t) ∧
      ∀ z, discrepancy a m Y i t z ≤ B := by
  choose M hM using fun i => (ref.compact i).exists_bound_of_continuous
    (ref.smooth i).continuous
  let D := stopBudget P 10 N + ∑ i, |M i|
  refine ⟨(Average.ν L).real univ * D^2,mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _),?_⟩
  intro w Λ Rₘ C K D' S pw pl e P₀ R Q rate pt a m i t
  have h := m.sample.bound i
  constructor
  · unfold discrepancy
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    have m : Measurable (fun z : Space × Space => m.g i (WithLp.toLp 2 (t,z.1)) z.2) :=
      h.1.comp (show Measurable (fun z : Space × Space => (WithLp.toLp 2 (t,z.1),z.2))
        by fun_prop)
    have y : Measurable (fun z : Space × Space => Y i (t,z.2)) :=
      (ref.smooth i).continuous.measurable.comp (by fun_prop : Measurable
        (fun z : Space × Space => (t,z.2)))
    exact ((m.sub y).pow_const (2:ℕ)).stronglyMeasurable
  intro z
  have iu : Integrable (fun _ : Space => D^2) (Average.ν L) :=
    integrableOn_const (isCompact_closedBall (0:Space) L).measure_lt_top.ne
  have est (p : Space) :
      (m.g i (WithLp.toLp 2 (t,z)) p - Y i (t,p))^2 ≤ D^2 := by
    rw [← sq_abs,← Real.norm_eq_abs]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have a := h.2 (WithLp.toLp 2 (t,z)) p
    refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
    · rw [Real.norm_of_nonneg a.1]; exact a.2
    exact (hM i _).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f:=fun j => |M j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)))
  unfold discrepancy
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) iu (ae_of_all _ est)).trans ?_
  rw [integral_const,smul_eq_mul]


theorem slot (z : Spacetime) (i : Fin 6) :
    (fun p => cellsOf L m.g z (i,p)) =ᵐ[Average.ν L] m.g i z := by
  let f := fun i => m.g i z
  have mf : Measurable (Function.uncurry f) :=
    measurable_from_prod_countable_right fun j => (m.sample.bound j).1.of_uncurry_left
  have c : IntegrableOn (Function.uncurry f) (allSlots L) Species.μ := by
    have a : IntegrableOn (fun _ => stopBudget P 10 N) (allSlots L) Species.μ :=
      integrableOn_const (allSlots_finite L)
    refine a.mono' mf.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    have b := (m.sample.bound y.1).2 z y.2
    exact (Real.norm_of_nonneg b.1).trans_le b.2
  have ms : MeasurableSet (allSlots L) := MeasurableSet.univ.prod measurableSet_closedBall
  have j : Integrable (crop L (Function.uncurry f)) Species.μ :=
    (integrable_indicator_iff ms).mpr c
  have h : ⇑(cellsOf L m.g z) =ᵐ[Species.μ] crop L (Function.uncurry f) := by
    rw [cellsOf,cellOf,dite_eq_left j]
    exact j.coeFn_toL1
  filter_upwards [ae_restrict_of_ae (species_ae h i),
    ae_restrict_mem measurableSet_closedBall] with p g l
  rw [g,crop,indicator_of_mem (show (i,p) ∈ allSlots L from ⟨mem_univ _,l⟩)]
  rfl


end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
