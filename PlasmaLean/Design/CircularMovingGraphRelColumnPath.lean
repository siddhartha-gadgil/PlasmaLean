/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnSample
public import PlasmaLean.Design.CircularMovingGraphRelColumnControl
public import PlasmaLean.Design.CircularMovingGraphRelColumnEnergyIntensity

/-! # Phase ceilings and weak kinetic paths of the projected model -/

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
open scoped RealInnerProductSpace ContDiff


variable {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i} {T ρ M N P R δ W h b : ℝ}
    {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {hr : ∀ i, Measurable (rate i)}
    {p : 0 ≤ T} {k : MaxwellGroup.Kernel} {n : Space} {D : Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}

variable {S : ℝ}
    (r : Model m q pm k p D n W (ρ+δ⁻¹) M N P R (a.gain hr δ) x₀ u₀ u f)

include r

theorem Model.fuel (pd : 0 < δ) (j : Start q M P R x₀) (t : ℝ) (ht : t ∈ Icc 0 T) :
    Capped fuels M (f t) := by
  have c : Capped fuels M x₀ := Eventually.mono j.box (fun _ hy _ => hy)
  exact fuel_extended (m:=m) (q:=q) (pm:=pm) (k:=k) (p:=p) (D:=D) (u:=u)
    r.extended j.box (a.bounded hr pd) (a.capped hr pd) a.safe.start.le c t ht

theorem Model.path (ps : 0 ≤ S) (le : S ≤ T) :
    Pulse.KineticPath (a.prefix le) hr m pm ps (E k p u) (B k p D u) δ x₀ f :=
  ⟨r.equation.cont,fun _ ht => r.box _ (Icc_subset_Icc_right le ht),
    fun {_} c w {_} ht => Column.compact_identity (m:=m) (q:=q) (pm:=pm)
      (D:=E k p u) (H:=B k p D u) (a:=a) (h:=hr) (δ:=δ) r.equation c w
        (Icc_subset_Icc_right le ht)⟩

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
