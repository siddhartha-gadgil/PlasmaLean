/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureFields

/-! # Closed-time representatives for the same weak kinetic pulse -/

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


abbrev Trace (m : Solution v pw pl e 10 p P P₀ R N Q L s rate a.data.total 10)
    (U : ℝ → Space → Cell) :=
  Every.Traces v.a.p P masses (charges e) rate 10 L (Λ*R+10) (P.A+10*N)
    m.g a.data.total (field v pw pl) (v.H ∘ Dilation.back Λ) m.J U

abbrev functionals (m : Solution v pw pl e 10 p P P₀ R N Q L s rate a.data.total 10) :=
  Every.outputs v.a.p P masses (charges e) rate L m.g a.data.total (field v pw pl)
    (v.H ∘ Dilation.back Λ) m.J

theorem trace (n : 0 ≤ P.A+10*N) (sg : Sample.Singular L rate) :
    ∃ U, Trace a m U := by
  have c : Continuous (v.H ∘ Dilation.back Λ) := by
    unfold Dilation.back
    exact v.field_continuous.comp (by fun_prop)
  exact m.whole.every (by norm_num) n c.measurable
    ((c.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
    masses_pos m.meas sg

theorem trace_unique (tr : Trace a m U) {t : ℝ} (ht : t ∈ Icc 0 10)
    {f h : Flight.Species.Phase → ℝ} (ih : Integrable h ν)
    (l : Every.Slice h (functionals a m) t f) : ∀ᵐ x, ⇑(U t x) =ᵐ[Species.μ] fun y => f (x,y) := by
  have i := l.int ih
  let F := i.toL1 f
  have eq : ∀ᵐ x, ⇑(atPoint F x) =ᵐ[Species.μ] fun y => f (x,y) := by
    filter_upwards [RelFiber.curry_ae ENNReal.one_ne_top F,
      Measure.ae_ae_of_ae_prod i.coeFn_toL1] with x a b
    exact a.trans b
  suffices e : U t =ᵐ[volume] atPoint F by
    filter_upwards [e,eq] with x v w
    rwa [v]
  apply separate
  intro d
  have m : Integrable (fun x => d.read (atPoint F x)) := by
    obtain ⟨C,_,h⟩ := d.bounded
    have j := i.mul_bdd (d.meas.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun y => h y.2)
    apply j.integral_prod_left.congr
    filter_upwards [eq] with x c
    apply integral_congr_ae
    filter_upwards [c] with y v
    exact congrArg (· * d.weight y) v.symm
  apply ae_eq_of_integral_contDiff_smul_eq (read_int tr d t).locallyIntegrable m.locallyIntegrable
  intro a ca ka
  obtain ⟨φ,j,k,h⟩ := d.test ca ka
  have a := tr.trace t ht φ j k
  have b := (Every.pairing (t:=t) i (atPoint F) eq j).trans (l.test φ j k)
  simpa only [h _ ht,smul_eq_mul] using a.trans b.symm


end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
