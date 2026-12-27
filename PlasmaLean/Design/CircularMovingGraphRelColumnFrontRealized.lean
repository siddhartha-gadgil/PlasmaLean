/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnFrontEstimate

/-! # Transfer of the planar reference field and exterior cells to the strip law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped RealInnerProductSpace ContDiff NNReal Convolution
open Rel.Kernel

namespace Front
open Flight Flight.Species

open Kernel.Local.Reaction

/-- A measurable version of the occupied phase, with the same extension as cellsOf. -/
def slot (L : ℝ) (g : Fin 6 → ℝ × ℝ → Space → ℝ) (i : Fin 6) (y : Phase) :=
  if ‖y.2‖ ≤ L then g i y.1 y.2 else 0

def discrepancy (L : ℝ) (g : Fin 6 → ℝ × ℝ → Space → ℝ) (i : Fin 6)
    (f : ℝ × Space → ℝ) (y : Phase) := |slot L g i y - f (y.1.1,y.2)|

variable {T C L σ Z R : ℝ} {g : Fin 6 → ℝ × ℝ → Space → ℝ}
    {f : ℝ × Space → ℝ} {i : Fin 6}

theorem discrepancy_meas (h : Kinetic.PhaseBox C g) (m : Measurable f) :
    Measurable (discrepancy L g i f) :=
  by
    have u : Measurable (slot L g i) := Measurable.ite
      (measurableSet_le measurable_snd.norm measurable_const) (h i).1 measurable_const
    exact continuous_abs.measurable.comp
      (u.sub (m.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))

theorem exterior_ae (h : Kinetic.PhaseBox C g) (m : Measurable f)
    (a : ∀ᵐ x ∂Planar.slab T, x.1 < σ*x.2 → σ*x.2 < Z-x.1 →
      ∀ᵐ p, (cellsOf L g x) (i,p) = f (x.1,p)) :
    ∀ᵐ y ∂region T R, y.1.1 < σ*y.1.2 → σ*y.1.2 < Z-y.1.1 →
      discrepancy L g i f y = 0 := by
  unfold region
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
  · have n : MeasurableSet {y : Phase | y.1.1 < σ*y.1.2} :=
      measurableSet_lt (by fun_prop) (by fun_prop)
    have q : MeasurableSet {y : Phase | σ*y.1.2 < Z-y.1.1} :=
      measurableSet_lt (by fun_prop) (by fun_prop)
    simp only [imp_iff_not_or]
    exact n.compl.union (q.compl.union ((discrepancy_meas (L:=L) (i:=i) h m)
      (measurableSet_singleton 0)))
  filter_upwards [a] with x hx
  by_cases c : x.1 < σ*x.2 ∧ σ*x.2 < Z-x.1
  · filter_upwards [ae_restrict_of_ae (hx c.1 c.2),
      ae_restrict_of_ae (species_ae (h.data x L) i)] with p hp hq _ _
    have t : slot L g i (x,p) = (cellsOf L g x) (i,p) := by
      rw [hq]
      simp [slot,crop,allSlots,indicator]
    simp [discrepancy,t,hp]
  exact ae_of_all _ fun _ l r => (c ⟨l,r⟩).elim

variable {e M P D : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

/-- The only analytic input beyond the exterior cell identity and a measurable
reference representative is the one-point Kato inequality. -/
theorem realized {A N : ℝ} (pr : 0 ≤ R) (pa : 0 ≤ A) (pn : 0 ≤ N) (z : 2*T < Z)
    (s : |σ| = 1) (m : Measurable f)
    (a : ∀ᵐ x ∂Planar.slab T, x.1 < σ*x.2 → σ*x.2 < Z-x.1 →
      ∀ᵐ p, (cellsOf L (linePhase r.b r.g) x) (i,p) = f (x.1,p))
    (law : Kato T R A N i (fun y => chargeForce r i y.1 y.2)
      (discrepancy L (linePhase r.b r.g) i f)) :
    ∃ B, Data T R A N B Z σ i (fun y => chargeForce r i y.1 y.2)
      (discrepancy L (linePhase r.b r.g) i f) := by
  obtain ⟨B,b,j⟩ := actual_smoothing r i
  obtain ⟨_,_,hb⟩ := j 1 zero_lt_one le_rfl
  have h := r.solution.bounds.phase
  exact ⟨B,r.pt.le,pr,pa,pn,b,z,s,(discrepancy_meas h m).aestronglyMeasurable,
    (Measure.quasiMeasurePreserving_fst.ae hb).mono (fun y hy => hy.2.2.1 y.2),
    ae_of_all _ fun _ => abs_nonneg _,exterior_ae h m a,law⟩

end Front
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
