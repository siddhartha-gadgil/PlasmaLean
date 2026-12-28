/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupRayBalance

/-! # Signed deviations on the actual self-consistent Maxwell pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Mild.Pulse Pulse.Retarded MaxwellGroup.Kirchhoff
open Average (V V_smooth)

namespace Stability

namespace Supremum


variable {x₀ : Total} {T ρ P M N R J δ l B : ℝ}
    {G : ℝ → Cell → Cell} {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {D H : Flight.Field} {a : Mild.Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {χ : Pulse.Weight} {Y : Pulse.Exterior.Profile} {V₀ : ℝ → Cell}
    {b : Space} {t : ℝ} {f g : ℝ → Total}

variable {A L I E K W U C : ℝ}

variable {F : Symbol} {c : Retarded.Profile} {κ : Space → ℝ}

variable {k : MaxwellGroup.Kernel} {p : 0 ≤ T}
    {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T}


def signedSource (h : ∀ i, Measurable (rate i)) (δ : ℝ) (f g : ℝ → Total) (s : ℝ) :=
  g s+(multi h δ).generator 1 δ (f s)

theorem test_support (y : Pulse.Test χ) :
    ∃ C : Set (ℝ × Point), IsCompact C ∧ ∀ t : ℝ, ∀ᵐ z ∂ν,
      (t,z.1,z.2.2) ∉ C → y.density t z = 0 := by
  refine ⟨⋃ i, tsupport (χ i),isCompact_iUnion (fun i => (y.supp i).isCompact),?_⟩
  intro t
  filter_upwards [y.density_ae t] with z e m
  rw [e]
  by_contra a
  exact m (mem_iUnion.mpr ⟨z.2.1,subset_tsupport _ a⟩)

theorem Window.signed (w : Window b J Y χ)
    (r : Mild.Pulse a h m pm k p D δ R x₀ u₀ u f) :
    let d := w.test.density
    let E := Species.E k p u
    let H := Species.B k p D u
    let j := (Pulse.stream_test m q E H w.smooth w.compact pm).density
    let y := fun s => f s-d s
    Signed T m q pm E H y (signedSource h δ y (Pulse.residual a h δ f d j)) := by
  intro d E H j y
  have eq (s : ℝ) : signedSource h δ y (Pulse.residual a h δ f d j) s =
      a.net h δ s (f s) - j s := by
    rw [Mild.Source.net,a.split,signedSource,Pulse.residual]
    unfold y
    rw [map_sub]
    abel
  have c : Continuous j := Pulse.Test.density_cont _
  refine ⟨r.evolution.equation.cont.sub w.test.density_cont,
    (r.net_cont.sub c).congr (fun t => (eq t).symm),?_,
    fun _ ht => w.deviation r.evolution.equation ht⟩
  obtain ⟨X,a₁,s₁⟩ := r.support
  obtain ⟨Z,a₂,s₂⟩ := test_support w.test
  obtain ⟨W,a₃,s₃⟩ := test_support (Pulse.stream_test m q E H w.smooth w.compact pm)
  refine ⟨X ∪ Z ∪ W,(a₁.union a₂).union a₃,?_⟩
  intro t ht
  filter_upwards [s₁ t ht,s₂ t,s₃ t,Lp.coeFn_sub (f t) (d t),
    Lp.coeFn_sub (a.net h δ t (f t)) (j t)] with z at₁ at₂ at₃ u v x
  obtain ⟨i,o⟩ := at₁ (fun h => x (.inl (.inl h)))
  have l : d t z = 0 := at₂ (fun h => x (.inl (.inr h)))
  have m : j t z = 0 := at₃ (fun h => x (.inr h))
  unfold y at *
  rw [eq,u,v,Pi.sub_apply,Pi.sub_apply,i,o,l,m,sub_zero]
  exact ⟨rfl,rfl⟩

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
