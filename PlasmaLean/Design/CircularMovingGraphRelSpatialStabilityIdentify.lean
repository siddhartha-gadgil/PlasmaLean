/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityClosed

/-! # Identifying a stable trace with the kinetic solution -/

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

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

open Pulse.Every

abbrev Traced (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol)
    (u : ℝ → Space → Cell) :=
  Every.Traces a.p P masses (charges e) rate 10 L (Λ*R+10) (P.A+10*N)
    r.g (r.run 0).w (r.run 0).u₀ (H ∘ Dilation.back Λ) r.J u

abbrev rhs (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol) :=
  Every.outputs a.p P masses (charges e) rate L r.g (r.run 0).w (r.run 0).u₀
    (H ∘ Dilation.back Λ) r.J

/-- Every measurable kinetic trace represents the same density at
each prescribed time. There is no restriction on the exceptional times
in the construction of the trace. -/
theorem identify (p : Traced r u) {t : ℝ} (ht : t ∈ Icc 0 10)
    {f h : Phase → ℝ} (ih : Integrable h ν)
    (l : Every.Slice h (rhs r) t f) : ∀ᵐ x, ⇑(u t x) =ᵐ[Species.μ] fun y => f (x,y) := by
  have i := l.int ih
  let F := i.toL1 f
  have eq : ∀ᵐ x, ⇑(atPoint F x) =ᵐ[Species.μ] fun y => f (x,y) := by
    filter_upwards [RelFiber.curry_ae ENNReal.one_ne_top F,
      Measure.ae_ae_of_ae_prod i.coeFn_toL1] with x a b
    exact a.trans b
  suffices e : u t =ᵐ[volume] atPoint F by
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
  apply ae_eq_of_integral_contDiff_smul_eq (read_int p d t).locallyIntegrable m.locallyIntegrable
  intro a ca ka
  obtain ⟨φ,j,k,h⟩ := d.test ca ka
  have a := p.trace t ht φ j k
  have b := (Every.pairing (t:=t) i (atPoint F) eq j).trans (l.test φ j k)
  simpa only [h _ ht,smul_eq_mul] using a.trans b.symm

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
