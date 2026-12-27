/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutKineticSum

/-! # Building the four-species correction from capped phase laws -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace Cuts
namespace Capped

open Bath.Burn.Retain PhaseMoment Metric

variable {W E A O B bad D : Set Space} {L M R r : ℝ}
  {k : Finset (Fin 3 → ℤ)} (u : Fin 4 → Capped W) (m : Fin 4 → ℝ)

def gridCorrection (k : Finset (Fin 3 → ℤ)) :=
  thermalGrid k (fun j => (u j).number) (fun j => (u j).current √(m j/2))
    (∑ j, (u j).dispersion (m j))

def numberBound := ∑ j, (u j).M * (cap (u j).R).real univ
def speedBound := ∑ j, √(m j/2)

theorem number_le (i : Fin 4) (t : ℝ) (x : Space) :
    (u i).number t x ≤ numberBound u := by
  have h := ((u i).parts (h := fun _ => 1) contDiff_const).slice t x
  have b := integral_mono_ae h (integrable_const (u i).M) (((u i).bd t x).mono
    (fun p hp => by simpa [part] using hp.1.2))
  rw [integral_const,smul_eq_mul,mul_comm] at b
  exact b.trans (Finset.single_le_sum (f := fun j => (u j).M * (cap (u j).R).real univ)
    (fun j _ => mul_nonneg (u j).nonneg measureReal_nonneg) (Finset.mem_univ _))

theorem controlled (mw : MeasurableSet W) (pm : ∀ i, 0 < m i)
    (eq : ∀ i, (u i).V = speedField (m i))
    (g : Grid E W k) (tube : Tube A O B R M L bad) (pr : 0 ≤ r) (rg : r + 2 ≤ R)
    (quiet : ∀ i t, t ∈ I → ∀ᵐ x ∂volume.restrict W,
      x ∉ cthickening r (frontier (Dilation.back L ⁻¹' A)) →
      x ∉ cthickening r (frontier (Dilation.back L ⁻¹' O)) →
        (u i).current √(m i/2) t x = 0) :
    (gridCorrection u m k).Controlled W bad (speedBound m) (numberBound u) := by
  refine g.controlled tube pr rg (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _)
    (Finset.sum_nonneg fun i _ => mul_nonneg (u i).nonneg measureReal_nonneg)
    (Cube.Weak.four mw fun i => ((u i).energy (pm i)).2.2) ?_
    (fun i t _ => ae_of_all _ (number_le u i t)) quiet
  intro i
  refine (u i).moments (ae_of_all _ fun p => ?_)
  exact ((u i).scaled (pm i) (eq i) p).1.trans
    (Finset.single_le_sum (f := fun j => √(m j/2)) (fun _ _ => Real.sqrt_nonneg _)
      (Finset.mem_univ _))

theorem centered {V : ℝ} (pm : ∀ i, 0 < m i) (g : Grid E W k)
    (valid : (gridCorrection u m k).Valid W V)
    (d : Regular D) (sub : D ⊆ E) (dw : D ⊆ W) {t : ℝ} (ht : t ∈ I) :
    mass D (∑ j, (u j).lab (m j)) t - (gridCorrection u m k).bulk D t =
    ∑ i ∈ k, ∑ j : Fin 4, ∫ x in D ∩ unitCube i,
      centeredMoment ((gridCorrection u m k).c (i,j)) ((u j).raw (m j)) t x := by
  have i (f : ℝ → Space → ℝ) (a : Cube.Weak W f) : IntegrableOn (f t) D := by
    obtain ⟨M,_,_,b⟩ := a
    have h := b.density t ht
    exact IntegrableOn.of_bound d.bd.measure_lt_top h.1.aestronglyMeasurable M
      (h.2.filter_mono (ae_mono (Measure.restrict_mono dw le_rfl)))
  refine g.centered valid d sub dw ht (raw := fun j => (u j).raw (m j)) ?_
    (fun j => i _ ((u j).energy (pm j)).2.1) ?_
  · change IntegrableOn (fun x => (∑ j, (u j).lab (m j)) t x) D
    simp only [Finset.sum_apply]
    exact integrable_finsetSum _ fun j _ => i _ ((u j).energy (pm j)).1
  filter_upwards with x
  simp only [Finset.sum_apply,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => (u j).lab_sub (pm j) t x


/-- Reflection symmetry of the microscopic distribution, even just almost
everywhere on the cap, removes the directed contribution on undisturbed cubes. -/
theorem quiet_of_even (a : Capped W) {b mass t : ℝ} {x : Space}
    (eq : a.V = speedField mass)
    (even : ∀ᵐ p ∂cap a.R, a.f t x (-p) = a.f t x p) : a.current b t x = 0 := by
  let F := transport a.f a.V (fun _ => 1) t x
  let g := (ball (0:Space) a.R).indicator F
  have h : (∫ p, g (-p)) = ∫ p, -g p := by
    apply integral_congr_ae
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mp even] with p hp
    have z : -p ∈ ball (0:Space) a.R ↔ p ∈ ball (0:Space) a.R := by simp [mem_ball]
    by_cases q : p ∈ ball (0:Space) a.R
    · simp [g,indicator_of_mem (z.mpr q),indicator_of_mem q,F,transport,hp q,eq,
        speedField,shellEnergy]
    simp [g,indicator_of_notMem q,indicator_of_notMem (mt z.mp q)]
  rw [integral_neg_eq_self,integral_neg] at h
  have e : (∫ p, g p) = 0 := by
    have z : (2:ℝ) • (∫ p, g p) = 0 := by rw [two_smul,← eq_neg_iff_add_eq_zero]; exact h
    exact (smul_eq_zero.mp z).resolve_left (by norm_num)
  unfold g at e
  rw [integral_indicator measurableSet_ball] at e
  exact (congrArg (fun y : Space => b • y) e).trans (smul_zero b)

end Capped
end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
