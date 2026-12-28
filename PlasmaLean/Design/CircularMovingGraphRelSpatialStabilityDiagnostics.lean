/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityBand

/-! # Core and edge readouts for measured kinetic perturbations -/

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

open Cuts PhaseData Contract Rel.Transfer
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}
    {t δ : ℝ}


abbrev Survey.band (q : Survey v W B d D Λ) (z : ℝ) :=
  annulus q.Z (SI.light*Λ) z

variable {z : ℝ}

theorem Survey.band_data (q : Survey v W B d D Λ) (h : 1 ≤ SI.light*Λ)
    (hz : z ∈ Icc (0:ℝ) 1) :
    MeasurableSet (q.band z) ∧ q.band z ⊆ q.E ∧
    volume (q.band z) ≠ ⊤ ∧ 0 < volume.real (q.band z) := by
  have p : 0 < resolution (SI.light*Λ) := Real.rpow_pos_of_pos (zero_lt_one.trans_le h) _
  have i : min 1 (z+resolution (SI.light*Λ)) ∈ Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (by linarith [hz.1]),min_le_left _ _⟩
  have j : max 0 (z-resolution (SI.light*Λ)) ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (by linarith [hz.2])⟩
  have n := q.tested.cuts
  exact ⟨(n.reg _ i).op.measurableSet.diff (n.reg _ j).op.measurableSet,
    sdiff_subset.trans (n.sub_E i),
    ((n.reg _ i).bd.subset sdiff_subset).measure_lt_top.ne,
    (mul_pos p n.geometry.pos).trans_le (annulus_volume n h hz)⟩

structure Bands (q : Survey v W B d D Λ) (x : Rel.Kernel.Zone a c 1)
    (y : Rel.Kernel.Zone a c 0.9) (u : ℝ → Space → Cell) (F : ℝ) : Prop where
  large : 1 ≤ SI.light*Λ
  core : ∀ z ∈ Icc (0:ℝ) (q.tested.cuts.geometry.θ/2),
    q.band z ⊆ scaledInner v (SI.light*Λ)
  edge : q.band 1 ⊆ q.E \ scaledInner v (SI.light*Λ)
  mean : ∀ z ∈ Icc (0:ℝ) 1, ∀ t ∈ Retain.I,
    Mean (q.band z) (gap v Λ x y u t) (bandCost F)

open Burn.Operating
private theorem window {t : ℝ} (a : Retain.Reference) (ht : t ∈ Retain.I)
    (i : PulseSpecies) :
    a.count i t ∈ Icc 0.4 1 ∧ a.temp i t ∈ Icc 0 20 := by
  have z := a.temperature_margin ht i
  refine ⟨⟨?_,a.number_le ht i⟩,⟨by linarith [z.1],by linarith [z.2]⟩⟩
  have m := a.number_margin ht i
  cases i <;> norm_num [Burn.Operating.charge] at m ⊢ <;> linarith


theorem Bands.diagnostics (j : Bands q x y u F)
    (th : Spatial.Thermal σ a.p P u) (size : σ.maxCount ≤ F)
    (h : Observed q.tested.cuts (σ.signals (Operation.powers a.p P u)) σ.meter q.k
      (SI.light*Λ) tol electric l') (ha : a.Sharp) :
    ProfileMargins q.tested.cuts.geometry (x.reference ha) (y.reference ha) l' := by
  let n := q.tested.cuts
  let a := x.reference ha
  let b := y.reference ha
  have ineq (r) (hr : r ∈ Icc (0:ℝ) (n.geometry.θ/2)) (t) (ht : t ∈ Retain.I) (i) :
      Retain.Reference.density n.geometry a b r i t - 5*10^18 ≤ ((l'.volume r).species i).density t ∧
      Retain.Reference.temperature n.geometry a b r i t - 0.25 ≤
        ((l'.volume r).species i).temperature t := by
    have k : r ≤ n.geometry.θ := by linarith [hr.2,n.geometry.inner]
    have m : r ∈ Icc (0:ℝ) 1 := ⟨hr.1,k.trans n.geometry.outer.le⟩
    obtain ⟨md,s,_⟩ := q.band_data j.large m
    obtain ⟨pn,pt⟩ := window a ht i
    have g : (1:ℝ)*x.number i t ∈ Icc 0.3 1 := by
      rw [one_mul]
      change a.count i t ∈ _
      exact ⟨by linarith [pn.1],pn.2⟩
    have e := (j.mean r m t ht).band x md
      (s.trans (subset_closure.trans q.tested.wall)) th ht size i g pt
      (fun _ hz => Or.inl ((gap_values _).1 (j.core r hr hz)))
    rw [h.profile.density r m t ht,h.profile.temperature r m t ht]
    simp only [Retain.Reference.density,Retain.Reference.temperature,ite_eq_left k]
    rw [one_mul] at e
    exact ⟨e.1,e.2.1⟩
  refine ⟨fun r hr t ht i => (ineq r hr t ht i).1,fun r hr t ht i => (ineq r hr t ht i).2,?_⟩
  intro t ht i
  obtain ⟨md,s,_⟩ := q.band_data j.large (show (1:ℝ) ∈ Icc 0 1 by simp)
  obtain ⟨pn,pt⟩ := window b ht i
  have e := (j.mean 1 (by simp) t ht).band y md (s.trans (subset_closure.trans q.tested.wall))
    th ht size i (show 0.9*b.count i t ∈ Icc (0.3:ℝ) 1 by
      constructor <;> linarith [pn.1,pn.2]) pt (fun z hz => by
        by_cases w : z ∈ scaledOuter v (SI.light*Λ)
        · exact Or.inl ((gap_values z).2.1 (j.edge hz).2 w)
        exact Or.inr ((gap_values z).2.2 w))
  rw [h.profile.temperature 1 (by simp) t ht]
  simp only [Retain.Reference.temperature,ite_eq_right (not_le.mpr q.tested.cuts.geometry.outer)]
  exact e.2.2.trans (add_le_add_right (by norm_num) _)

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
