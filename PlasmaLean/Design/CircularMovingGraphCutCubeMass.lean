/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutCubeRate
public import PlasmaLean.Design.CircularMovingGraphCutLedgerSeal

/-! # Time regularity of all corrected moments from weak balances -/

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

namespace Cube
open Bath.Burn.Retain
open scoped NNReal

variable {D W F : Set Space} {M V : ℝ} {ρ S : ℝ → Space → ℝ}
  {J : ℝ → Space → Space}

/-- Including the integrated source in the cut flux estimate controls
the full mass. The density and source may each have either sign. -/
theorem mass_varies (d : Regular D) (sub : D ⊆ W) (b : Balance W 10 M ρ S J) :
    Varies (mass D ρ) := by
  obtain ⟨K,k⟩ := b.lipschitz d sub
  have pm := b.pos
  refine ⟨⟨K + volume.real D*M,by positivity⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro t ht s hs
  have q := k.dist_le_mul t ht s hs
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := mass D S) (a := s) (b := t) (C := volume.real D * M) (by
      intro x hx
      have y := uIcc_subset_Icc hs ht (Ioc_subset_Icc_self hx)
      have j := (b.source x y).filter_mono (ae_mono (Measure.restrict_mono sub le_rfl))
      have i := norm_integral_le_of_norm_le (integrableOn_const (C := M)
        (d.bd.measure_lt_top (μ := volume)).ne) j
      simpa only [mass,setIntegral_const,smul_eq_mul] using i)
  have e := intervalIntegral.integral_add_adjacent_intervals
    (b.source_int d sub (by norm_num : (0:ℝ) ∈ I) hs) (b.source_int d sub hs ht)
  rw [Real.dist_eq,Real.dist_eq] at q ⊢
  rw [Real.norm_eq_abs] at h
  change _ ≤ (K + volume.real D*M) * |t-s|
  unfold exported at q
  rw [abs_le] at h q ⊢
  constructor <;> linarith

private theorem norm_le_three (x : Space) : ‖x‖ ≤ ‖x 0‖ + ‖x 1‖ + ‖x 2‖ := by
  have z := EuclideanSpace.norm_sq_eq x
  rw [Fin.sum_univ_three] at z
  nlinarith [norm_nonneg x,norm_nonneg (x 0),norm_nonneg (x 1),norm_nonneg (x 2),
    mul_nonneg (norm_nonneg (x 0)) (norm_nonneg (x 1)),
    mul_nonneg (add_nonneg (norm_nonneg (x 0)) (norm_nonneg (x 1))) (norm_nonneg (x 2))]

theorem vector_varies {w : ℝ → Space} (h : ∀ i : Fin 3, Varies (fun t => w t i)) :
    Varies w := by
  obtain ⟨A,a⟩ := h 0
  obtain ⟨B,b⟩ := h 1
  obtain ⟨C,c⟩ := h 2
  refine ⟨A+B+C,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro t ht s hs
  have i := a.dist_le_mul t ht s hs
  have j := b.dist_le_mul t ht s hs
  have k := c.dist_le_mul t ht s hs
  rw [dist_eq_norm] at i j k ⊢
  refine (norm_le_three _).trans ?_
  change ‖w t 0 - w s 0‖ + ‖w t 1 - w s 1‖ + ‖w t 2 - w s 2‖ ≤ _
  push_cast
  linarith

def Weak (W : Set Space) (ρ : ℝ → Space → ℝ) : Prop :=
  ∃ M S J, Balance W 10 M ρ S J

theorem Weak.varies (u : Weak W ρ) (d : Regular D) (sub : D ⊆ W) :
    Varies (mass D ρ) := by
  obtain ⟨_,_,_,b⟩ := u
  exact mass_varies d sub b

def vector (D : Set Space) (P : ℝ → Space → Space) (t : ℝ) :=
  ∫ x in D, P t x

theorem vector_integral_varies (d : Regular D) (sub : D ⊆ W)
    (b : ∀ i : Fin 3, Weak W (fun t x => J t x i))
    (u : ∀ t ∈ I, IntegrableOn (J t) D) :
    Varies (vector D J) := by
  refine vector_varies fun i => ?_
  obtain ⟨K,k⟩ := (b i).varies d sub
  have e : ∀ t ∈ I, mass D (fun t x => J t x i) t = vector D J t i :=
    fun t ht => (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (u t ht)
  refine ⟨K,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro t ht s hs
  rw [← e t ht,← e s hs]
  exact k.dist_le_mul t ht s hs

/-- A separate weak balance for each test (count, three scaled first
moments). The support bound holds on each time slice. -/
structure Moments (W : Set Space) (V : ℝ) (ρ : ℝ → Space → ℝ)
    (J : ℝ → Space → Space) : Prop where
  count : Weak W ρ
  first : ∀ i : Fin 3, Weak W (fun t x => J t x i)
  measurable : ∀ t ∈ I, Measurable (J t)
  limit : ∀ t ∈ I, ∀ᵐ x ∂volume.restrict W, 0 ≤ ρ t x ∧ ‖J t x‖ ≤ ρ t x * V

variable {t : ℝ}

theorem Moments.count_int (u : Moments W V ρ J) (d : Regular D) (sub : D ⊆ W)
    (ht : t ∈ I) : IntegrableOn (ρ t) D := by
  obtain ⟨M,_,_,b⟩ := u.count
  have r := b.density t ht
  exact IntegrableOn.of_bound d.bd.measure_lt_top r.1.aestronglyMeasurable M
    (r.2.filter_mono (ae_mono (Measure.restrict_mono sub le_rfl)))

theorem Moments.vector_int (u : Moments W V ρ J) (d : Regular D) (sub : D ⊆ W)
    (ht : t ∈ I) : IntegrableOn (J t) D := by
  refine ((u.count_int d sub ht).mul_const V).mono' (u.measurable t ht).aestronglyMeasurable ?_
  exact ((u.limit t ht).filter_mono (ae_mono (Measure.restrict_mono sub le_rfl))).mono
    (fun _ h => h.2)

theorem Moments.vector_bound (u : Moments W V ρ J) (d : Regular D) (sub : D ⊆ W)
    (ht : t ∈ I) : ‖vector D J t‖ ≤ mass D ρ t * V := by
  rw [mass,← integral_mul_const]
  refine norm_integral_le_of_norm_le ((u.count_int d sub ht).mul_const V) ?_
  exact ((u.limit t ht).filter_mono (ae_mono (Measure.restrict_mono sub le_rfl))).mono
    (fun _ h => h.2)

def reading (D F : Set Space) (ρ : ℝ → Space → ℝ) (J : ℝ → Space → Space)
    (t : ℝ) : Sample :=
  ⟨mass F ρ t,vector F J t,mass (D ∩ F) ρ t,vector (D ∩ F) J t⟩

theorem Moments.track (u : Moments W V ρ J) (d : Regular D) (c : Regular F) (sub : F ⊆ W) :
    Track V (reading D F ρ J) := by
  have j := d.inter c
  have s : D ∩ F ⊆ W := inter_subset_right.trans sub
  refine ⟨?_,u.count.varies c sub,vector_integral_varies c sub u.first (fun _ => u.vector_int c sub),
    u.count.varies j s,vector_integral_varies j s u.first (fun _ => u.vector_int j s)⟩
  intro t ht
  have pos := (u.limit t ht).mono (fun _ h => h.1)
  exact ⟨u.vector_bound c sub ht,u.vector_bound j s ht,
    integral_nonneg_of_ae (pos.filter_mono (ae_mono (Measure.restrict_mono s le_rfl))),
    setIntegral_mono_set (u.count_int c sub ht)
      (pos.filter_mono (ae_mono (Measure.restrict_mono sub le_rfl)))
      (ae_of_all _ (fun _ x => inter_subset_right x))⟩

end Cube
end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
