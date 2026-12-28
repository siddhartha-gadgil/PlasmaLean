/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionEdgeWindow

/-! # Local pressure discrepancy with a prescribed detector and rate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

variable {D A W : Set Space} {M R E η l : ℝ} {g : Space → ℝ}
  {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

/-- Quantitative form of the obstruction. Once the detector, virial
rate, and scalar-to-flux comparisons are supplied, the amplitude,
minimum volume and interval length use only arithmetic and integrals.
The rate and the detector may depend on the represented run. -/
theorem local_threshold (o : IsOpen W) (d : IsCompact D)
    (b : Balance W 10 M ρ S J) {a y C p : ℝ}
    (ha : a ∈ Icc (0:ℝ) 10) (hy : y ∈ Icc (0:ℝ) 10) (ay : a < y)
    (c : ContDiff ℝ ∞ g) (k : HasCompactSupport g) (s : tsupport g ⊆ W)
    (n : ∀ x, 0 ≤ g x) (pg : 0 < ∫ x in D, g x)
    (e : (∫ x, g x) ≤ 2 * (∫ x in D, g x))
    (hl : l = 2 * (2+(y-a)) * M/(y-a) + 3) (pc : 0 ≤ C)
    (rate : ∀ t ∈ Icc a y, ∀ w ∈ Icc a y,
      ‖testFlux g J w - testFlux g J t‖ ≤ C * |w-t|)
    (pr : 0 ≤ R) (r : ∀ x ∈ tsupport g, g x*l + ‖fderiv ℝ g x‖*M ≤ R)
    (pe : 0 ≤ E) (pp : 0 < p) {err : ℝ → Space → ℝ}
    (me : ∀ t ∈ Icc (0:ℝ) 10, Measurable (err t))
    (good : ∀ t ∈ Icc a y, ∀ η : ℝ, 0 < η → η ≤ p → ∀ᵐ x ∂volume,
      x ∈ tsupport g → err t x ≤ η →
      (x ∈ D → g x*l ≤ fderiv ℝ g x (J t x)) ∧ (x ∉ D → ‖J t x‖ ≤ E*η)) :
    let G := ∫ x in D, g x
    let H := ∫ x, ‖fderiv ℝ g x‖
    let ε := min p (G/(1+H*E))
    ∃ u v, a ≤ u ∧ u < v ∧ v ≤ y ∧ v-u = min ((y-a)/2) (G/(2*(C+1))) ∧
      ∀ t ∈ Ioo u v, ENNReal.ofReal (G/(R+1)) ≤
        volume {x | x ∈ tsupport g ∧ ε < err t x} := by
  intro G H ε
  have hh : 0 ≤ H := integral_nonneg fun _ => norm_nonneg _
  have m := b.pos
  have z := sub_pos.mpr ay
  have pl : 0 ≤ l := by rw [hl]; positivity
  have hε : 0 < ε := by unfold ε G; positivity
  obtain ⟨u,v,h,i,j,w,x⟩ := virial_window o b ha hy ay c k s n pg e hl pc rate
  refine ⟨u,v,h,i,j,w,?_⟩
  intro t ht
  have a' : t ∈ Icc a y := ⟨h.trans ht.1.le,ht.2.le.trans j⟩
  have q : t ∈ Icc (0:ℝ) 10 := ⟨ha.1.trans a'.1,a'.2.trans hy.2⟩
  apply threshold hh pr pe hε (min_le_right _ _) (x t ht)
  have ma : MeasurableSet {z | z ∈ tsupport g ∧ ε < err t z} :=
    (isClosed_tsupport g).measurableSet.inter (measurableSet_lt measurable_const (me t q))
  apply flux_loss d o.measurableSet b q c k s n hε.le pe pl r ma (fun _ a => a.1)
  filter_upwards [good t a' ε hε (min_le_left _ _)] with z hz e f
  exact hz e (le_of_not_gt fun l => f ⟨e,l⟩)

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
