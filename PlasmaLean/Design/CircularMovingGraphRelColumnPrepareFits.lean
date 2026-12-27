/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPrepare

/-! # Pointwise column bounds from the three-dimensional launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species
open scoped NNReal
open Kernel.Local.Reaction Rel.Transfer

namespace Column

variable {q : Fin 6 → ℝ} {M P R : ℝ} {w : Total} {l : Seed q}

def vacuumSeed (q : Fin 6 → ℝ) : Seed q :=
  ⟨fun _ => 0,continuous_const,HasCompactSupport.zero,fun _ => le_rfl,by simp⟩

theorem fits_vacuum (q : Fin 6 → ℝ) (m : 0 ≤ M) (P : ℝ) :
    Fits (vacuumSeed q) M P := fun _ => ⟨m,fun _ => rfl⟩

theorem Fits.enlarge (h : Fits l M P) {Q : ℝ} (le : P ≤ Q) :
    Fits l M Q :=
  fun y => ⟨(h y).1,fun k => (h y).2 (mt (fun a => closedBall_subset_closedBall le a) k)⟩

/-- On an open occupied patch the continuous momentum distribution inherits
the exact pointwise bounds of the almost-everywhere spatial launch. -/
theorem fits_start (st : Start q M P R w) {B : Set Space} (op : IsOpen B) (b : B.Nonempty)
    (eq : ∀ᵐ z ∂ν, z.1 ∈ B → w z = l.val z.2) : Fits l M P := by
  have a : ∀ᵐ x : Space, ∀ᵐ y ∂Species.μ, x ∈ B →
      l.val y ≤ M ∧ (y.2 ∉ closedBall 0 P → l.val y = 0) := by
    apply Measure.ae_ae_of_ae_prod (p := fun z : Phase => z.1 ∈ B → l.val z.2 ≤ M ∧ (z.2.2 ∉ closedBall 0 P → l.val z.2 = 0))
    filter_upwards [st.box,st.momentum,eq] with z hb hs hz h
    rw [← hz h]
    exact ⟨hb.2,hs⟩
  obtain ⟨x,hx,j⟩ := (Measure.dense_of_ae a).inter_open_nonempty B op b
  change ∀ᵐ y ∂Species.μ, x ∈ B → l.val y ≤ M ∧ (y.2 ∉ closedBall 0 P → l.val y = 0) at j
  have good := j.mono fun _ h => h hx
  rintro ⟨i,y⟩
  have c : Continuous (fun p => l.val (i,p)) := l.cont.comp (continuous_const.prodMk continuous_id)
  have e := species_ae good i
  refine ⟨(isClosed_le c (continuous_const (y:=M))).closure_subset
    (Measure.dense_of_ae (e.mono fun _ k => k.1) y),fun h => ?_⟩
  have m : ∀ᵐ p : Space, p ∈ closedBall (0:Space) P ∪ {p | l.val (i,p) = 0} := by
    filter_upwards [e] with p hp
    exact or_iff_not_imp_left.mpr hp.2
  exact ((isClosed_closedBall.union (isClosed_eq c continuous_const)).closure_subset
    (Measure.dense_of_ae m y)).resolve_left h

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
