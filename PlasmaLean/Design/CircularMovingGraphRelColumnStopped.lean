/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPath

/-! # Simultaneous phase limits of stopped two-sided launches -/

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

open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction

variable {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i} {T ρ M N P R W L S : ℝ}
    {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {hr : ∀ i, Measurable (rate i)}
    {p : 0 ≤ T} {k : ℕ → MaxwellGroup.Kernel} {h δ τ : ℕ → ℝ}
    {x₀ : Total} {H : ℝ → Space} {v : MemLp (traceField axis W H) 2 volume}
    {u : ℕ → History T} {f : ℕ → ℝ → Total}
    (r : ∀ n, Model m q pm (k n) p noField axis W (ρ+(δ n)⁻¹) M N P R (a.gain hr (δ n))
      x₀ (RelBackground.coilState v) (u n) (f n))
    (j : Start q M P R x₀) (pr : 0 ≤ R)
    (pd : ∀ n, 0 < δ n) (unit : ∀ n, (k n).UnitAt (h n))
    (w : ∀ n, Stop q (E (k n) p (u n)) (R+T) P T L (τ n))
    (pt : Tendsto τ atTop (𝓝 S))

include r j pr pd unit w pt

theorem stopped_sample (ct : ∀ i, ContinuousOn (rate i) (Ioi 0))
    (pos : ∀ i, ∀ v > 0, 0 ≤ rate i v) (pl : 0 < L) (ps : 0 < S)
    {C : ℝ} (cf : M+T*N ≤ C) (ca : ρ*(M+T*N)+N ≤ C)
    {s : Sensors} {P' : Parameters} (box : M+T*N ≤ s.v.M)
    (fuel : M ≤ P'.A) (fast : Continuous s.w.χ) (outer : Continuous s.v.χ) :
    ∃ F z g, Pulse.Sample τ f S L C (fun _ => 0) s P' F z g := by
  have pc := add_nonneg a.safe.start.le (mul_nonneg p a.safe.growth)
  have b (n) : M+τ n*N ≤ M+T*N :=
    add_le_add_right (mul_le_mul_of_nonneg_right (w n).le a.safe.growth) _
  have e (n t) (ht : t ∈ Icc 0 (τ n)) := (r n).support j pr (pd n) (w n) ht
  refine Pulse.KineticPath.sample (T := τ) (a := fun n => a.prefix (w n).le)
    (p := fun n => (w n).pos.le) (Q₁ := fun n => E (k n) p (u n))
    (Q₂ := fun n => B (k n) p noField (u n)) (x₀ := fun _ => x₀)
    (ρ := fun _ => ρ) (M := fun _ => M) (N := fun _ => N) (P := fun _ => P)
    (G := fun _ => G) (f := f) (h := hr) (pm := pm) (δ := δ)
    (fun n => (r n).path (w n).pos.le (w n).le) ct pos pd
    (fun n => (b n).trans cf)
    (fun n => (add_le_add_left (mul_le_mul_of_nonneg_left (b n) a.safe.loss) _).trans ca)
    pl e ps (fun t ht => (pt.eventually (lt_mem_nhds ht)).mono fun _ h => le_of_lt h)
    (fun n _ ht => ((r n).uniform_box (Icc_subset_Icc_right (w n).le ht)).mono box)
    ?_ fast outer (fun _ => 0) ?_
  · intro n t ht
    filter_upwards [(r n).fuel (pd n) j t (Icc_subset_Icc_right (w n).le ht)] with y l i
    exact ⟨(l i).1,(l i).2.trans fuel⟩
  intro d _
  refine ⟨fieldCeiling q T W (M+T*N) L ‖RelBackground.coilState v‖,fun n t ht => ?_⟩
  exact (r n).field_bound (unit n) (w n).le pc (fun _ i =>
    add_le_add_right (mul_le_mul_of_nonneg_right (i.2.trans (w n).le) a.safe.growth) _)
      (e n) ht 0 d

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
